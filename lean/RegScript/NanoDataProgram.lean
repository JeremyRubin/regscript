import RegScript.NanoOriginalVerify
import RegScript.NanoMountedAtoms
import RegScript.NanoNamedBankAtom
import RegScript.NanoMountedCall

namespace RegScript.NanoBase.RawSpend
open MountedTrace PresentedScan ReleaseControl TapeWalk OperandFrame

/-- Decoded register, arithmetic and deque instructions whose mounted
execution preserves the complete scalar/source machine relation. -/
inductive DataAtom : Atom → Prop
  | value (op : OrdinaryRow.Op) (h : UInt8) (args : Bytes) (header : h.toNat/16=11) :
    DataAtom (.ordinary h (OrdinaryRow.opcode op::args))
  | numeric (h k : UInt8) (args : Bytes) (header : h.toNat/16=11) (kind : WalkArithmetic.handles k.toNat) :
    DataAtom (.ordinary h (k::args))
  | bank (dst kind id age) : DataAtom (.bank dst kind id age)

/-- Membership is determined by the parsed bytecode. A direct call
may select any admitted routine containing the same data operations. -/
def DataProgram (v : Funded) : Prop :=
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  (∀ code,scan d false d.main=.code code → ∀ pc op os, AtomPath.At pc op os code →
    DataAtom op ∨ ∃ id,op=.call id) ∧
  (∀ wire∈d.routines,∀ r,routine d wire=some r → ∀ pc op os, AtomPath.At pc op os r.code → DataAtom op)

private theorem dataStep (i : Input s extra) (unborrowed : i.borrowed=none) (ops : Handlers (M s extra))
    (callee : Bool) (call : Call (M s extra)) (invoke : Invoke ReleaseMachine.State) (host : ReleaseMachine.Host)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st) (pc len w ifs)
    (positioned : TapeRefinement.Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w op) (member : DataAtom op) :
    Option.Rel (holds i refs os)
      (ControlBranch.eval (TapeWalk.atom (ports s extra) (PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra)
        (by decide) ops) callee call pc w refs ifs) f)
      (runAtom (TapeInvocation.relative origin (MountedRelease.effects host i.directory)) invoke os ifs pc st op) := by
  have impossible (slot) (bad : i.borrowed=some slot) : False := by rw [unborrowed] at bad;contradiction
  cases member with
  | value op head args group =>
    exact ordinaryAtom _ refs os f st _ op head args pc len w ifs _ ops callee call h positioned group tok (fun x bad => (impossible x bad).elim)
  | numeric head k args group valid =>
    exact numericAtom _ refs os f st _ head k valid args pc len w ifs _ ops callee call h positioned group tok (fun x bad => (impossible x bad).elim)
  | bank dst kind id age =>
    exact namedBankAtom _ ops callee call refs os f st h pc len w ifs dst kind id age positioned tok
      (fun x bad => (impossible x bad).elim) (fun x bad => (impossible x bad).elim)

theorem data_instructions (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (s : PresentedFrame.Shape)
    (stream : Bytes) (v : Funded) (parsed : DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2)
    (covered : DataProgram v) : InstructionAgreement tx idx input s stream v := by
  intro ad fits defs authenticated reported routines ordinary
  constructor
  intro refs os f st h pc len w op ifs depth span ordered located positioned tok
  obtain ⟨body,scanned,leaf⟩ := located
  rcases covered.1 body scanned _ _ _ leaf with data | ⟨id,rfl⟩
  · exact dataStep _ rfl _ false _ _ _ refs os f st h pc len w ifs positioned tok data
  · let t := TransactionFields.shape tx
    let ext := storage t (WalkTransaction.width+WalkCurve.width)
    let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
    let i : Input s ext := ⟨ad,d,stream,fits,Context tx idx,none⟩
    have safe : BorrowedSafe i := by intro slot bad;contradiction
    have safeCond : ConditionSafe i := by intro slot bad;contradiction
    apply mainCall i safe safeCond (handlers t s) (hostFor tx idx input v.layout.1) v.layout.1.program
      v.layout.2.1 v.layout.2.2 rfl reported parsed defs routines ordinary
      refs os f st h pc len w ifs id depth tok
    intro span _
    constructor
    intro rs ords g t held at_ rest width a cond _ _ _ found pos token
    obtain ⟨wire,inDir,r,read,_,_,_,where_⟩ := found
    exact dataStep _ rfl _ true _ _ _ rs ords g t held at_ rest width cond pos token (covered.2 wire inDir r read _ _ _ where_)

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
    exact data_instructions _ _ _ _ _ _ (parseFunded _ _ _ _ _ _ _ funded) (covered v funded)
  cases ann with
  | none => exact verify_eq_of_instructions tx idx [stream,item,control] ticks installed
  | some a => exact verify_eq_of_instructions tx idx [stream,item,control,a] ticks installed

end RegScript.NanoBase.RawSpend
