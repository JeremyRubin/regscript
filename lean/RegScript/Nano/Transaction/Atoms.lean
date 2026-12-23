import RegScript.Nano.Transaction.Route

namespace RegScript.NanoBase.RawSpend
open ReleaseControl VM

/-- Wire operands of transaction-aware instructions. -/
inductive TransactionAtom : Atom → Prop
  | sighash (h flag : UInt8) (family : h.toNat/16=13) : TransactionAtom (.ordinary h [flag])
  | lock (sel : UInt8) (mode : CTimelock.Mode) :
      TransactionAtom (.ordinary (WalkTransaction.lockHeader mode) [sel])

end RegScript.NanoBase.RawSpend
