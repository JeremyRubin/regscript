import RegScript.NanoOriginalVerify
import RegScript.NanoMountedAtoms
import RegScript.NanoMountedBankPush

namespace RegScript.NanoBase.RawSpend
open MountedTrace PresentedScan ReleaseControl TapeWalk OperandFrame

/-- Decoded register, arithmetic and deque instructions whose mounted
execution preserves the complete scalar/source machine relation. -/
inductive DataAtom : Atom → Prop
  | value (op : OrdinaryRow.Op) (h : UInt8) (args : Bytes) (header : h.toNat/16=11) :
    DataAtom (.ordinary h (OrdinaryRow.opcode op::args))
  | numeric (h k : UInt8) (args : Bytes) (header : h.toNat/16=11) (kind : WalkArithmetic.handles k.toNat) :
    DataAtom (.ordinary h (k::args))
  | count (dst kind id age) (family : WalkBank.family kind=5) : DataAtom (.bank dst kind id age)
  | push (dst kind id age) (overwrite : Bool) (family : WalkBank.family kind=if overwrite then 1 else 2) :
    DataAtom (.bank dst kind id age)

/-- Membership is a property of the parsed instruction tree. It depends
on program bytes and excludes any assumption about verifier execution. -/
def DataProgram (v : Funded) : Prop :=
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  ∀ code,scan d false d.main=.code code →
    ∀ pc op os, AtomPath.At pc op os code → DataAtom op

theorem data_instructions (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (s : PresentedFrame.Shape)
    (stream : Bytes) (v : Funded) (covered : DataProgram v) : InstructionAgreement tx idx input s stream v := by
  intro ad fits defs authenticated reported parsed ordinary
  constructor
  intro refs os f st h pc len w op ifs depth span ordered located positioned tok
  obtain ⟨body,scanned,leaf⟩ := located
  have member := covered body scanned _ _ _ leaf
  cases member with
  | value op head args group =>
    exact ordinaryAtom _ refs os f st _ op head args pc len w ifs _ _ false _ h positioned group tok (fun _ bad => nomatch bad)
  | numeric head k args group valid =>
    exact numericAtom _ refs os f st _ head k valid args pc len w ifs _ _ false _ h positioned group tok (fun _ bad => nomatch bad)
  | count dst kind id age family =>
    exact countAtom _ _ false _ refs os f st h pc len w ifs dst kind id age tok family (fun _ bad => nomatch bad)
  | push dst kind id age over family =>
    exact pushAtom _ _ false _ refs os f st h pc len w ifs dst kind id age over tok family
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

/-- From the original witness to the Base receipt for a main program
over the covered atoms. IF and REPEAT may enclose these instructions. -/
theorem data_receipt_eq (tx : Host.Tx) (idx : UInt32) (i : Host.Input) (chosen : tx.inputs[idx.toNat]?=some i)
    (stream item control : Bytes) (ann : Option Bytes) (ticks : UInt32)
    (covered : ∀ v,fundedInput i.spent.script stream item control ann ticks=some v → DataProgram v) :
    spend tx idx stream item control ann ticks=BaseMode.verify tx idx ([stream,item,control]++ann.toList) ticks := by
  have installed : ∀ input,tx.inputs[idx.toNat]?=some input → ∀ v,fundedInput input.spent.script stream item control ann ticks=some v →
      InstructionAgreement tx idx input (PresentedFrame.forWidth 34 stream item control ann) stream v := by
    intro input selected v funded
    have same := Option.some.inj (chosen.symm.trans selected)
    subst input
    exact data_instructions _ _ _ _ _ _ (covered v funded)
  cases ann with
  | none => exact verify_eq_of_instructions tx idx [stream,item,control] ticks installed
  | some a => exact verify_eq_of_instructions tx idx [stream,item,control,a] ticks installed

end RegScript.NanoBase.RawSpend
