import RegScript.NanoOriginalVerify
import RegScript.NanoMountedAtoms
import RegScript.NanoNamedBankAtom
import RegScript.NanoMountedBatchAtom
import RegScript.NanoBorrowedRegions
import RegScript.NanoTransactionStep
import RegScript.NanoMountedDepth
import RegScript.NanoMountedAltPop
import RegScript.NanoMountedAltPush
import RegScript.NanoMountedPick
import RegScript.NanoPayloadRead

namespace RegScript.NanoBase.RawSpend
open MountedTrace PresentedScan ReleaseControl TapeWalk OperandFrame

/-- Decoded register, arithmetic, bank and transaction instructions
whose mounted execution preserves the scalar/source machine relation. -/
inductive DataAtom : Atom → Prop
  | value (op : OrdinaryRow.Op) (h : UInt8) (args : Bytes) (header : h.toNat/16=11) :
    DataAtom (.ordinary h (OrdinaryRow.opcode op::args))
  | numeric (h k : UInt8) (args : Bytes) (header : h.toNat/16=11) (kind : WalkArithmetic.handles k.toNat) :
    DataAtom (.ordinary h (k::args))
  | read (h n : UInt8) (header : h.toNat/16=0) : DataAtom (.ordinary h [n])
  | pick (h : UInt8) (take : Bool) (args : Bytes) (header : h.toNat/16=11) :
    DataAtom (.ordinary h ((if take then 24 else 23)::args))
  | depth (h : UInt8) (args : Bytes) (header : h.toNat/16=11) : DataAtom (.ordinary h (22::args))
  | toAlt (h : UInt8) (args : Bytes) (header : h.toNat/16=11) : DataAtom (.ordinary h (25::args))
  | fromAlt (h : UInt8) (args : Bytes) (header : h.toNat/16=11) : DataAtom (.ordinary h (26::args))
  | transaction {op : Atom} (covered : TransactionAtom op) : DataAtom op
  | bank (dst kind id age) : DataAtom (.bank dst kind id age)

/-- Membership is determined by the parsed bytecode. Direct and scheduled
calls may enter any admitted routine containing these operations. -/
def DataProgram (v : Funded) : Prop :=
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  (∀ code,scan d false d.main=.code code → ∀ pc op os, AtomPath.At pc op os code →
    DataAtom op ∨ (∃ id,op=.call id) ∨ (∃ b,op=.batch b)) ∧
  (∀ wire∈d.routines,∀ r,routine d wire=some r → ∀ pc op os, AtomPath.At pc op os r.code → DataAtom op)

private theorem dataStep (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (selected : tx.inputs[idx.toNat]?=some input) (v : Funded)
    (i : Input s (TransactionArm.extra (TransactionFields.shape tx))) (context : i.context=Context tx idx) (regions : BorrowedRegions i)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some v.layout.1)
    (inputStream : v.layout.1.stream=i.stream ∧ i.stream.length<2^64)
    (directory : i.directory=v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin))
    (report : DirectoryMachine.Reports (v.layout.1.program.map UInt8.toFin) v.layout.2.1.header (MountedScan.registers s i.admission) v.layout.2)
    (parsed : DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2)
    (callee : Bool) (origin : Nat) (main : callee=false → origin=v.layout.2.1.main.start)
    (call : Call (TransactionArm.M (TransactionFields.shape tx) s)) (invoke : Invoke ReleaseMachine.State)
    (refs os) (f : Frame (TransactionArm.M (TransactionFields.shape tx) s)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (pc len w ifs) (op : Atom) (start : origin≤pc)
    (ordered : callee=false → TapeRefinement.Ordered (ports s _) refs) (path : AtomPath.Located i.directory callee origin os pc op)
    (positioned : TapeRefinement.Positioned (ports s _) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w op) (member : DataAtom op) :
    let sh := TransactionFields.shape tx
    let extra := TransactionArm.extra sh
    let ops := PresentedExecution.handlers s cells extra (handlers sh s)
    Option.Rel (holds i refs os)
      (ControlBranch.eval (TapeWalk.atom (ports s extra) (PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra)
        (by decide) ops) callee call pc w refs ifs) f)
      (runAtom (TapeInvocation.relative origin (MountedRelease.effects (hostFor tx idx input v.layout.1) i.directory)) invoke os ifs pc st op) := by
  let sh := TransactionFields.shape tx
  let ops := PresentedExecution.handlers s cells (TransactionArm.extra sh) (handlers sh s)
  cases member with
  | value op head args group =>
    exact ordinaryAtom _ refs os f st _ op head args pc len w ifs _ ops callee call h positioned group tok regions.rows
  | numeric head k args group valid =>
    exact numericAtom _ refs os f st _ head k valid args pc len w ifs _ ops callee call h positioned group tok regions.arithmetic
  | read head width family =>
    exact readAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h _ head width
      pc len w ifs _ family tok regions.payload
  | pick head take args family =>
    exact pickAtom i ops callee call refs os f st h _ head take args pc len w ifs _ family tok positioned
      regions.arithmetic regions.meter
  | depth head args family =>
    exact depthAtom i ops callee call refs os f st h _ head args pc len w ifs _ family tok regions.arithmetic
  | toAlt head args family =>
    exact toAltAtom i ops callee call refs os f st h _ head args pc len w ifs _ family tok positioned
      regions.arithmetic regions.meter
  | fromAlt head args family =>
    exact fromAltAtom i ops callee call refs os f st h _ head args pc len w ifs _ family tok
      regions.arithmetic regions.meter
  | transaction covered =>
    exact transactionStep s tx idx input selected v.layout.1 i context auth v.layout.2.1 v.layout.2.2 directory report parsed
      callee origin main call invoke refs os f st h pc len w ifs _ start ordered path positioned tok covered regions.transaction
  | bank dst kind id age =>
    exact namedBankAtom _ ops callee call refs os f st h pc len w ifs dst kind id age positioned tok
      regions.store regions.meter

private theorem batchRelative (e : Effects σ) (call : Invoke σ) (origin : Nat) (os : List Nat) (ifs pc : Nat) (st : σ) (b : ReleaseBatch.Batch) :
    runAtom (TapeInvocation.relative origin e) call os ifs pc st (.batch b)=runAtom e call os ifs pc st (.batch b) := rfl

set_option maxHeartbeats 1000000 in
theorem data_instructions (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (selected : tx.inputs[idx.toNat]?=some input) (s : PresentedFrame.Shape)
    (stream : Bytes) (v : Funded) (parsed : DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2)
    (inputStream : v.layout.1.stream=stream ∧ stream.length<2^64) (covered : DataProgram v) : InstructionAgreement tx idx input s stream v := by
  intro ad fits defs authenticated reported routines ordinary
  let t := TransactionFields.shape tx
  let ext := TransactionArm.extra t
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  let i : Input s ext := ⟨ad,d,stream,fits,Context tx idx,none⟩
  let main := BorrowedRegions.main i rfl
  let one := dataStep s tx idx input selected v i rfl main authenticated inputStream rfl reported parsed
  have definition (borrow : Option (Layout 8 (M s ext))) (regions : BorrowedRegions {i with borrowed:=borrow}) (span : DirectorySpans.Span) :
      Operations {i with borrowed:=borrow} (mountedArms s ext (handlers t s)) true span.start (fun _ _ _ => reject)
        (TapeInvocation.relative span.start (MountedRelease.effects (hostFor tx idx input v.layout.1) d)) (fun _ _ _ _ => none) := by
    constructor
    intro rs ords g state held at_ rest width a cond _ start ordered found pos token
    have membership : DataAtom a := by
      obtain ⟨wire,inDir,r,read,_,_,_,where_⟩ := found
      exact covered.2 wire inDir r read _ _ _ where_
    exact dataStep s tx idx input selected v {i with borrowed:=borrow} rfl regions authenticated inputStream rfl reported parsed
      true _ (by intro bad;contradiction) _ _ rs ords g state held at_ rest width cond a start ordered found pos token membership
  constructor
  intro refs os f st h pc len w op ifs depth span ordered located positioned tok
  obtain ⟨body,scanned,leaf⟩ := located
  rcases covered.1 body scanned _ _ _ leaf with data | ⟨id,rfl⟩ | ⟨b,rfl⟩
  · exact one false _ (fun _ => rfl) _ _ refs os f st h pc len w ifs op span ordered ⟨body,scanned,leaf⟩ positioned tok data
  · exact mainCall i main.meter main.condition (handlers t s) (hostFor tx idx input v.layout.1) v.layout.1.program
      v.layout.2.1 v.layout.2.2 rfl reported parsed defs routines ordinary
      refs os f st h pc len w ifs id depth tok (fun span _ => definition none main span)
  · rw [batchRelative]
    exact mainBatch i rfl (handlers t s) (hostFor tx idx input v.layout.1) v.layout.1.program
      v.layout.2.1 v.layout.2.2 rfl reported parsed defs routines ordinary
      refs os f st h pc len w ifs b depth tok (fun span _ => definition _ (BorrowedRegions.visit i) span)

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
    exact data_instructions _ _ _ selected _ _ _ (parseFunded _ _ _ _ _ _ _ funded)
      (fundedStream _ _ _ _ _ _ v funded) (covered v funded)
  cases ann with
  | none => exact verify_eq_of_instructions tx idx [stream,item,control] ticks installed
  | some a => exact verify_eq_of_instructions tx idx [stream,item,control,a] ticks installed

end RegScript.NanoBase.RawSpend
