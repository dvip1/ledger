#!/usr/bin/env bash
# Build bin/ledger: lake checks the Lean and emits C; gcc compiles that C plus c/*.c and links.
# Proof modules (Proofs/, Spec/) are checked by `./build.sh proofs`; the executable never imports them.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:/opt/lean/bin:$PATH"
MODE="${1:-exe}"
if [ "$MODE" = proofs ]; then lake build Spec Proofs; exit 0; fi
# Executable modules (keep in sync with imports of Main.lean)
# lake does not track include_str inputs: stamp the asset hash into Ledger/Web.lean
touch web/proofs.txt
H="-- assets: $(cat web/* | sha256sum | cut -c1-16)"
grep -qx -- "$H" Ledger/Web.lean || { grep -v '^-- assets: ' Ledger/Web.lean > Ledger/Web.lean.tmp; echo "$H" >> Ledger/Web.lean.tmp; mv Ledger/Web.lean.tmp Ledger/Web.lean; }
MODS="$(ls Ledger/*.lean | sed 's|/|.|; s|\.lean$||') Main"
lake build $(for m in $MODS; do printf '%s:c ' "$m"; done) >/dev/null
PREFIX="$(lean --print-prefix)"
LEAN_INC="$PREFIX/include"; LEAN_LIB="$PREFIX/lib"
NOFP16=""; echo "int x;" | cc -mno-avx512fp16 -x c -c -o /dev/null - 2>/dev/null && NOFP16="-mno-avx512fp16"
CFLAGS="${CFLAGS:--O3 -march=native} $NOFP16 -fno-plt -pthread"
mkdir -p build/obj bin
pids=""; objs=""
for m in $MODS; do
  src=".lake/build/ir/${m//.//}.c"; o="build/obj/$m.o"; objs="$objs $o"
  if [ ! -f "$o" ] || [ "$src" -nt "$o" ]; then
    cc $CFLAGS -w -DNDEBUG -ffp-contract=off -c -o "$o" -I"$LEAN_INC" "$src" & pids="$pids $!"
  fi
done
for f in c/*.c; do
  o="build/obj/c_$(basename "$f" .c).o"; objs="$objs $o"
  cc $CFLAGS -Wall -Wextra -ffp-contract=off -c -o "$o" -I"$LEAN_INC" "$f" & pids="$pids $!"
done
for p in $pids; do wait "$p"; done
cc $CFLAGS -o bin/ledger $objs -L"$LEAN_LIB/lean" -Wl,--start-group -lInit -lStd -lleanrt -Wl,--end-group -lcadical \
  "$LEAN_LIB/libc++.a" "$LEAN_LIB/libc++abi.a" "$LEAN_LIB/libunwind.a" "$LEAN_LIB/libgmp.a" "$LEAN_LIB/libuv.a" \
  -luring -lcrypto -lpthread -ldl -lrt -lm
echo "built bin/ledger"
