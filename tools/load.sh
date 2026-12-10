#!/usr/bin/env bash
# Run the judge's load against a 2-core-limited server and report server CPU per request.
# usage: tools/load.sh N DURATION [extra judge args...]
#   env: PORT (18080), JUDGE (path to built judge), FRESH=1 wipes ./data first, TOKENS=... for -tokens mode
set -euo pipefail
cd "$(dirname "$0")/.."
N=${1:-1000}; DUR=${2:-30s}; shift 2 || true
PORT=${PORT:-18080}
JUDGE=${JUDGE:-/tmp/claude-1000/s/247698596775/scratchpad/judge}
LOG=${LOG:-/tmp/claude-1000/s/247698596775/scratchpad}
pkill -x ledger || true; sleep 0.3
[ "${FRESH:-1}" = 1 ] && rm -rf data
systemd-run --user --scope -q -p CPUQuota=200% -p MemoryMax=2G taskset -c 0,1 ./bin/ledger $PORT > $LOG/server.log 2>&1 &
for i in $(seq 50); do curl -sf localhost:$PORT/api/v1/logger/health >/dev/null && break; sleep 0.1; done
PID=$(pgrep -x ledger)
cpu() { awk '{print $14+$15}' /proc/$PID/stat; }
TCK=$(getconf CLK_TCK)
ARGS=(-url http://localhost:$PORT -devices $N -duration $DUR)
[ -n "${TOKENS:-}" ] && ARGS+=(-tokens "$TOKENS")
taskset -c 4-15 $JUDGE "${ARGS[@]}" "$@" > $LOG/judge.log 2>&1 &
JP=$!
until grep -q "^registered" $LOG/judge.log || ! kill -0 $JP 2>/dev/null; do sleep 0.2; done
sleep 3   # let the devices' random start offsets pass
c0=$(cpu); t0=$(date +%s.%N); r0=$(curl -s localhost:$PORT/api/v1/logger/health | grep -oE '"accepted":[0-9]+' | grep -oE '[0-9]+')
sleep ${WINDOW:-15}
c1=$(cpu); t1=$(date +%s.%N); r1=$(curl -s localhost:$PORT/api/v1/logger/health | grep -oE '"accepted":[0-9]+' | grep -oE '[0-9]+')
wait $JP || true
SENT=$(grep -oE 'ingest +[A-Z]+ +sent=[0-9]+' $LOG/judge.log | grep -oE '[0-9]+$' || echo 0)
grep -E "PASS|FAIL|VERDICT|registered" $LOG/judge.log | tail -12
python3 -c "
c=($c1-$c0)/$TCK; w=$t1-$t0; s=$r1-$r0
print(f'steady state: server cpu {c:.2f}s over {w:.1f}s = {100*c/w:.0f}% of one core; {s} readings accepted; cpu/reading = {1e6*c/max(s,1):.1f} us')"
echo "RSS: $(grep VmHWM /proc/$PID/status)"
