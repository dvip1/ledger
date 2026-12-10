import Ledger.Recover
import Ledger.Selftest
import Ledger.Bench

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--selftest" then return ← Ledger.Selftest.run
  if args.head? == some "--bench" then return ← Ledger.Bench.run
  let port := (args.head? >>= String.toNat?).getD 8080
  let dir := (args[1]?).getD "./data"
  let w ← Ledger.recover dir (← Ledger.unixNow)
  Ledger.run w dir port.toUInt32 w.jseg w.lowSeg
  return 0
