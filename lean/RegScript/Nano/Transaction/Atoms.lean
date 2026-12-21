import RegScript.Nano.Transaction.Route

namespace RegScript.NanoBase.RawSpend
open ReleaseControl VM

/-- Wire operands of the transaction-aware instructions. SAVE retains
all byte destinations so an invalid register still has a rejection case. -/
inductive TransactionAtom : Atom → Prop
  | sighash (h flag : UInt8) (family : h.toNat/16=13) : TransactionAtom (.ordinary h [flag])
  | lock (h sel : UInt8) (mode : CTimelock.Mode) (family : h.toNat/16=11) :
      TransactionAtom (.ordinary h [mode.op,sel])
  | selectSite (h sel : UInt8) (family : h.toNat/16=11) (kind : sel.toNat<254) :
      TransactionAtom (.ordinary h [0x1b,sel])
  | here (h : UInt8) (family : h.toNat/16=11) : TransactionAtom (.ordinary h [0x1b,0xff])
  | save (h dst : UInt8) (family : h.toNat/16=11) : TransactionAtom (.ordinary h [0x1b,0xfe,dst])

end RegScript.NanoBase.RawSpend
