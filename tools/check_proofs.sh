#!/usr/bin/env bash
# Check every proof, then list each theorem in Proofs/ with the axioms it depends on.
# Fails if any theorem depends on sorryAx, or on an axiom outside the allowed set
# (propext, Classical.choice, Quot.sound, and bv_decide's native certificate check).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Spec Proofs >/dev/null
THMS=$(grep -hoE "^theorem [A-Za-z0-9_.']+" Proofs/*.lean | awk '{print $2}')
F=build/axioms.lean; mkdir -p build
{ echo "import Proofs"; echo "open Ledger.Proofs"; for t in $THMS; do echo "#print axioms $t"; done; } > $F
OUT=$(LEAN_PATH=.lake/build/lib/lean lean $F 2>&1 | tr '\n' ' ' | sed "s/'Ledger/\n'Ledger/g" | sed '/^ *$/d')
echo "$OUT" | sed -E "s/depends on axioms: //; s/ +/ /g" | tee web/proofs.txt
N=$(echo "$THMS" | wc -l)
if echo "$OUT" | grep -q sorryAx; then echo "FAIL: a theorem uses sorry"; exit 1; fi
BAD=$(echo "$OUT" | grep -oE "\[[^]]*\]" | tr -d '[],' | tr ' ' '\n' | sed '/^$/d' | sort -u | grep -vE "^(propext|Classical.choice|Quot.sound|.*_native\.bv_decide\..*)$" || true)
if [ -n "$BAD" ]; then echo "FAIL: unexpected axioms: $BAD"; exit 1; fi
echo "OK: $N theorems, no sorry, axioms within {propext, Classical.choice, Quot.sound, bv_decide native}"
