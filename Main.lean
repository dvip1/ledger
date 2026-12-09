import Ledger.Recover
import Ledger.Selftest

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--selftest" then return ← Ledger.Selftest.run
  let port := (args.head? >>= String.toNat?).getD 8080
  let dir := (args[1]?).getD "./data"
  let w ← Ledger.recover dir
  Ledger.run w dir port.toUInt32 w.jseg w.lowSeg
  return 0
