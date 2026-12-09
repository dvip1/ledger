#!/usr/bin/env bash
# Full scored run with the judge's -crash-test: when the judge asks, kill -9 the server and restart it.
# usage: tools/crash.sh N DURATION     env: PORT, JUDGE, FRESH(=1), KILL_DELAY (s after the prompt)
set -uo pipefail
cd "$(dirname "$0")/.."
N=${1:-1000}; DUR=${2:-1m}
PORT=${PORT:-18080}
JUDGE=${JUDGE:-/tmp/claude-1000/s/247698596775/scratchpad/judge}
LOG=${LOG:-/tmp/claude-1000/s/247698596775/scratchpad}
start_server() {
  systemd-run --user --scope -q -p CPUQuota=200% -p MemoryMax=2G taskset -c 0,1 ./bin/ledger $PORT >> $LOG/server.log 2>&1 &
}
pkill -x ledger; sleep 0.3
[ "${FRESH:-1}" = 1 ] && rm -rf data
: > $LOG/server.log
start_server
for i in $(seq 100); do curl -sf localhost:$PORT/api/v1/logger/health >/dev/null && break; sleep 0.1; done
PID=$(pgrep -x ledger); TCK=$(getconf CLK_TCK)
taskset -c 4-15 $JUDGE -url http://localhost:$PORT -devices $N -duration $DUR -crash-test > $LOG/judge.log 2>&1 &
JPID=$!
while kill -0 $JPID 2>/dev/null; do
  if grep -q "CRASH TEST: kill" $LOG/judge.log; then
    sleep ${KILL_DELAY:-2}
    CPU=$(awk '{print $14+$15}' /proc/$PID/stat); RSS=$(grep VmHWM /proc/$PID/status)
    echo "server cpu before crash: $(python3 -c "print($CPU/$TCK)") s; $RSS"
    du -sb data | awk '{print "data before crash: "$1" bytes"}'
    T0=$(date +%s.%N)
    pkill -9 -x ledger; sleep 0.5
    start_server
    for i in $(seq 1200); do curl -sf localhost:$PORT/api/v1/logger/health >/dev/null && break; sleep 0.1; done
    echo "restart to healthy: $(python3 -c "print(round($(date +%s.%N)-$T0,2))") s"
    PID=$(pgrep -x ledger)
    break
  fi
  sleep 0.5
done
wait $JPID
grep -E "^(conformance|registration|ingest|queries|audit|crash|accepted|VERDICT)" $LOG/judge.log
grep -E "audit:" $LOG/judge.log | head -5
sleep ${SETTLE:-0}
du -sb data | awk '{print "data after run: "$1" bytes"}'
