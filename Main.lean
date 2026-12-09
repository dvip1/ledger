import Ledger.Server

def main (args : List String) : IO UInt32 := do
  let port := (args.head? >>= String.toNat?).getD 8080
  Ledger.run {} "./data" port.toUInt32 0 0
  return 0
