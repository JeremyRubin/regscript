import RegScript.Nano.Transaction.Route

namespace RegScript.NanoBase.RawSpend
open ReleaseControl VM

/-- Wire operands of transaction-aware instructions. -/
inductive TransactionAtom : Atom → Prop
  | sighash (h flag : UInt8) (family : h.toNat/16=13) : TransactionAtom (.ordinary h [flag])
  | lock (h sel : UInt8) (mode : CTimelock.Mode) (family : h.toNat/16=11) :
      TransactionAtom (.ordinary h [mode.op,sel])

end RegScript.NanoBase.RawSpend
