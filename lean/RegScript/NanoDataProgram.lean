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
import RegScript.NanoPathAtom
import RegScript.NanoChainAtom
import RegScript.NanoVectorAtom
import RegScript.NanoDoubleHashAtom
import RegScript.NanoEqualAtom
import RegScript.NanoEncodingBoundary
import RegScript.NanoDigitsAtom
import RegScript.NanoSumAtom
import RegScript.NanoJoinAtom
import RegScript.NanoSliceAtom
import RegScript.NanoJoinBitsAtom
import RegScript.NanoCurveRejected
import RegScript.NanoRawSchnorr
import RegScript.NanoMountedWordRead
import RegScript.NanoMountedLiteral
import RegScript.NanoReservedAtom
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
  | vector (h size count : UInt8) (tags : Bytes) (group : h.toNat/16=1) (extent : count.toNat=tags.length) :
    DataAtom (.ordinary h (size::count::tags))
  | path (h a b mode packed sel : UInt8) (group : h.toNat/16=7) : DataAtom (.ordinary h [a,b,mode,packed,sel])
  | chain (h a b stop packed count : UInt8) (tags : Bytes) (group : h.toNat/16=14) (extent : count.toNat=tags.length) :
    DataAtom (.ordinary h (a::b::stop::packed::count::tags))
  | slice (h flags start width out : UInt8) (group : h.toNat/16=3) : DataAtom (.ordinary h [flags,start,width,out])
  | joinBits (h x y shift out : UInt8) (group : h.toNat/16=4) : DataAtom (.ordinary h [x,y,shift,out])
  | join (h count : UInt8) (tags : Bytes) (group : h.toNat/16=6) (extent : count.toNat=tags.length) :
    DataAtom (.ordinary h (count::tags))
  | sum (h sel pivot out : UInt8) (group : h.toNat/16=10) : DataAtom (.ordinary h [sel,pivot,out])
  | digits (h sel off bits count : UInt8) (group : h.toNat/16=9) : DataAtom (.ordinary h [sel,off,bits,count])
  | encoding (h k : UInt8) (args : Bytes) (group : h.toNat/16=11) (lo : 44≤k.toNat) (hi : k.toNat≤46)
      (width : args.length=if k.toNat=44 then 1 else 2) : DataAtom (.ordinary h (k::args))
  | hash256 (h sel : UInt8) (group : h.toNat/16=11) : DataAtom (.ordinary h [14,sel])
  | equal (h : UInt8) (rhs : WalkEqual.Right) (group : h.toNat/16=12) : DataAtom (.ordinary h rhs.wire)
  | namedCurve (h : UInt8) (id : Fin 2) (group : h.toNat/16=11) : DataAtom (.ordinary h [35,0,id.val.toUInt8])
  | schnorr (h a b c : UInt8) (group : h.toNat/16=11) : DataAtom (.ordinary h [36,a,b,c])
  | wideCurve (h b : UInt8) (fields : Bytes) (group : h.toNat/16=11) (big : 66<b.toNat) :
    DataAtom (.ordinary h (35::b::fields))
  | explicitCurve (h b : UInt8) (fields : Bytes) (group : h.toNat/16=11)
      (positive : 0<b.toNat) (fit : b.toNat≤66) (extent : fields.length=6*b.toNat) :
    DataAtom (.ordinary h (35::b::fields))
  | literal (h : UInt8) (inline_ : Bool) (args : Bytes) (group : h.toNat/16=11)
      (arg : inline_=false → args=[]) : DataAtom (.ordinary h ((if inline_ then 0 else 1)::args))
  | readNumber (h : UInt8) (compact : Bool) (group : h.toNat/16=11) :
    DataAtom (.ordinary h [if compact then 43 else 42])
  | reserved (h argument : UInt8) (high : Bool) (group : h.toNat/16=11) :
    DataAtom (.ordinary h [if high then 31 else 30,argument])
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
  let d := i.directory
  let body := match scan d false d.main with | .code c => c | _ => []
  let host := {hostFor tx idx input v.layout.1 with mainSize:=d.main.length,siteAt:=fun ords offset => (VM.ExecFrame.mk (layoutCode body) d.main.length ords).siteAt offset}
  cases member with
  | value op head args group =>
    exact ordinaryAtom _ refs os f st _ op head args pc len w ifs _ ops callee call h positioned group tok regions.rows
  | numeric head k args group valid =>
    exact numericAtom _ refs os f st _ head k valid args pc len w ifs _ ops callee call h positioned group tok regions.arithmetic
  | vector head size count tags group extent =>
    exact vectorAtom i regions (handlers sh s) callee call refs os f st h host rfl head size count tags pc len w ifs _
      group extent positioned tok
  | path head a b mode packed sel group =>
    exact pathAtom i regions (handlers sh s) callee call refs os f st h host rfl v.layout.1 auth inputStream.1 inputStream.2
      head a b mode packed sel pc len w ifs _ group positioned tok
  | chain head a b stop packed count tags group extent =>
    exact chainAtom i regions (handlers sh s) callee call refs os f st h host rfl head a b stop packed count tags pc len w ifs _
      group extent positioned tok
  | slice head flags pos_ width out group =>
    exact sliceAtom i regions (handlers sh s) callee call refs os f st h host head flags pos_ width out pc len w ifs _
      group positioned tok
  | joinBits head x y shift out group =>
    exact joinBitsAtom i regions (handlers sh s) callee call refs os f st h host head x y shift out pc len w ifs _
      group positioned tok
  | join head count tags group extent =>
    exact joinAtom i regions (handlers sh s) callee call refs os f st h host head count tags pc len w ifs _ group extent positioned tok
  | sum head sel pivot out group =>
    exact sumAtom i regions (handlers sh s) callee call refs os f st h host head sel pivot out pc len w ifs _ group positioned tok
  | digits head sel off bits count group =>
    exact digitsAtom i regions (handlers sh s) callee call refs os f st h _ head sel off bits count pc len w ifs _
      group positioned tok
  | encoding head k args group lo hi width =>
    exact WalkEncoding.scannedAtom i ops callee call refs os f st h regions _ head k args pc len w ifs _ positioned group lo hi width tok
  | hash256 head sel group =>
    exact doubleHashAtom i regions (handlers sh s) callee call refs os f st h host rfl
      head sel pc len w ifs _ group positioned tok
  | equal head rhs group =>
    exact WalkEqual.atomStep i ops callee call refs os f st h _ head rhs pc len w ifs _ positioned group tok
      regions.meter regions.arithmetic
  | namedCurve head id group =>
    exact namedCurveAtom s tx idx refs os i context f st h _ head id pc len w ifs _ callee call group tok
      (fun slot borrow => (regions.transaction slot borrow).1)
  | schnorr head key sig msg group =>
    exact schnorrAtom s tx idx refs os i context f st h host (fun _ _ _ _ => rfl)
      head key sig msg pc len w ifs _ callee call group tok positioned (fun slot borrow =>
        ⟨(regions.transaction slot borrow).1,regions.store slot borrow⟩) regions.meter
  | wideCurve head width fields group big =>
    exact wideCurveAtom s tx refs os i f st h _ head width fields big pc len w ifs _ callee call group tok
  | explicitCurve head width fields group positive fit extent =>
    exact explicitCurveAtom s tx idx refs os i context f st h host rfl head width fields
      positive fit extent pc len w ifs _ callee call group tok (fun slot borrow => (regions.transaction slot borrow).1) regions.meter
  | literal head inline_ args group arg =>
    exact literalAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h _ head
      inline_ args pc len w ifs _ group tok arg regions.payload regions.meter
  | readNumber head compact group =>
    exact readNumberAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h _ head
      compact pc len w ifs _ group tok regions.payload regions.meter
  | reserved head argument high group =>
    exact reservedAtom i (handlers sh s) callee call refs os f st h _ head argument high pc len w ifs _ group tok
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
