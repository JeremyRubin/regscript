import RegScript.Nano.Mounted.ProductAtom
import RegScript.Nano.Original.Verify
import RegScript.Nano.Mounted.Atoms
import RegScript.Nano.Values.SizeProgram
import RegScript.Nano.Stack.NamedBankAtom
import RegScript.Nano.Mounted.BatchAtom
import RegScript.Nano.Storage.BorrowedRegions
import RegScript.Nano.Transaction.Step
import RegScript.Nano.Mounted.Depth
import RegScript.Nano.Path.Atom
import RegScript.Nano.Hashing.ChainAtom
import RegScript.Nano.Segments.VectorAtom
import RegScript.Nano.Hashing.DoubleHashAtom
import RegScript.Nano.Values.EqualAtom
import RegScript.Nano.Values.EncodingBoundary
import RegScript.Nano.Values.DigitsAtom
import RegScript.Nano.Values.ReductionAtom
import RegScript.Nano.Values.JoinAtom
import RegScript.Nano.Values.SliceAtom
import RegScript.Nano.Values.JoinBitsAtom
import RegScript.Nano.Curve.Rejected
import RegScript.Nano.Raw.Schnorr
import RegScript.Nano.Mounted.WordRead
import RegScript.Nano.Mounted.Literal
import RegScript.Nano.Values.ReservedAtom
import RegScript.Nano.Payload.Read

namespace RegScript.NanoBase.RawSpend
open MountedTrace PresentedScan ReleaseControl TapeWalk OperandFrame

/-- Decoded register, arithmetic, bank and transaction instructions
whose mounted execution preserves the scalar/source machine relation. -/
inductive DataAtom : Atom → Prop
  | verify (arg : UInt8) : DataAtom (.ordinary 82 [arg])
  | value (op : OrdinaryRow.Op) (h : UInt8) (args : Bytes) (header : h.toNat/16=11) :
    DataAtom (.ordinary h (OrdinaryRow.opcode op::args))
  | numeric (h k : UInt8) (args : Bytes) (header : h.toNat/16=11) (kind : WalkArithmetic.handles k.toNat) :
    DataAtom (.ordinary h (k::args))
  | product (h k : UInt8) (args : Bytes) (group : h.toNat/16=11)
      (ordinary : ReleaseSliceFields.policyForm k=none) (selected : ReleaseProduct.handles k=true)
      (size : args.length=if k=12 then 5 else 2) : DataAtom (.ordinary h (k::args))
  | vector (h field : UInt8) (tail tags : Bytes) (group : h.toNat/16=1)
      (shape : WalkHashOps.HashArgs field tail tags) : DataAtom (.ordinary h (field::tail))
  | path (h a b mode packed sel : UInt8) (group : h.toNat/16=7) : DataAtom (.ordinary h [a,b,mode,packed,sel])
  | chain (h a b stop packed count : UInt8) (tags : Bytes) (group : h.toNat/16=14) (extent : count.toNat=tags.length) :
    DataAtom (.ordinary h (a::b::stop::packed::count::tags))
  | slice (h : UInt8) (args : Bytes) (shape : SliceArgs h args) : DataAtom (.ordinary h args)
  | joinBits (h x y shift out : UInt8) (group : h.toNat/16=4) : DataAtom (.ordinary h [x,y,shift,out])
  | join (h count : UInt8) (tags : Bytes) (group : h.toNat/16=6) (extent : count.toNat=tags.length) :
    DataAtom (.ordinary h (count::tags))
  | reduction (h lhs rhs flags : UInt8) (group : h.toNat/16=10) : DataAtom (.ordinary h [lhs,rhs,flags])
  | digits (h hi lo off : UInt8) (group : h.toNat/16=9) : DataAtom (.ordinary h [hi,lo,off])
  | encoding (h k : UInt8) (args : Bytes) (group : h.toNat/16=11) (lo : 44≤k.toNat) (hi : k.toNat≤46)
      (width : args.length=if k.toNat=44 then 1 else 2) : DataAtom (.ordinary h (k::args))
  | hash256 (h sel : UInt8) (group : h.toNat/16=11) : DataAtom (.ordinary h [14,sel])
  | equal (h : UInt8) (rhs : WalkEqual.Right) (group : h.toNat/16=12) : DataAtom (.ordinary h rhs.wire)
  | namedCurve (id : Fin 2) : DataAtom (.ordinary 85 [0,id.val.toUInt8])
  | schnorr (h a b c : UInt8) (group : h.toNat/16=11) : DataAtom (.ordinary h [36,a,b,c])
  | wideCurve (b : UInt8) (fields : Bytes) (big : 66<b.toNat) :
    DataAtom (.ordinary 85 (b::fields))
  | explicitCurve (b : UInt8) (fields : Bytes)
      (positive : 0<b.toNat) (fit : b.toNat≤66) (extent : fields.length=6*b.toNat) :
    DataAtom (.ordinary 85 (b::fields))
  | argument (h : UInt8) (group : h.toNat/16=11) : DataAtom (.ordinary h [1])
  | constant (h b : UInt8) (rest : Bytes) (group : h.toNat/16=2) (plain : b≠255) :
    DataAtom (.ordinary h (b::rest))
  | special (h id : UInt8) (group : h.toNat/16=2) (valid : id.toNat≤ReleaseConstantFields.lastID) :
    DataAtom (.ordinary h [255,id])
  | readNumber (h : UInt8) (compact : Bool) (group : h.toNat/16=11) :
    DataAtom (.ordinary h [if compact then 43 else 42])
  | reserved (h argument : UInt8) (packed : h=90 ∨ h=91) :
    DataAtom (.ordinary h [argument])
  | read (h n : UInt8) (header : h.toNat/16=0) : DataAtom (.ordinary h [n])
  | transaction {op : Atom} (covered : TransactionAtom op) : DataAtom op
  | bank (dst kind id age) : DataAtom (.bank dst kind id age)

def Covered (op : Atom) : Prop :=
  DataAtom op ∨ (∃ dir,op=.call dir) ∨ (∃ b,op=.batch b)

/-- Membership is determined by the parsed bytecode. Direct calls and
batch records may enter any admitted routine containing these operations. -/
def DataProgram (v : Funded) : Prop :=
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  (∀ code,scan d none d.main=.code code → ∀ pc op os, AtomPath.At pc op os code → Covered op) ∧
  (∀ row ∈ d.starts.2.zip d.routines, ∀ r,routine d row=some r →
    ∀ pc op os, AtomPath.At pc op os r.code → Covered op)

private theorem dataStep (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (selected : tx.inputs[idx.toNat]?=some input) (v : Funded)
    (i : Input s (TransactionArm.extra (TransactionFields.shape tx))) (context : i.context=Context tx idx) (regions : BorrowedRegions i)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some v.layout.1)
    (program : DirectoryMachine.Input (MountedScan.registers s i.admission) (v.layout.1.program.map UInt8.toFin))
    (inputStream : v.layout.1.stream=i.stream ∧ i.stream.length<2^64)
    (callee : Bool) (origin : Nat)
    (call : Call (TransactionArm.M (TransactionFields.shape tx) s)) (invoke : Invoke ReleaseMachine.State)
    (refs os) (f : Frame (TransactionArm.M (TransactionFields.shape tx) s)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (pc len w ifs) (op : Atom) (start : origin≤pc)
    (positioned : TapeRefinement.Positioned (ports s _) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w op) (member : DataAtom op) :
    let sh := TransactionFields.shape tx
    let extra := TransactionArm.extra sh
    let ops := PresentedExecution.handlers s cells extra (handlers sh s)
    Option.Rel (holds i refs os)
      (ControlBranch.eval (TapeWalk.atom (ports s extra) (PresentedWalk.arms s 64 cells (PresentedExecution.workspace extra)
        (by decide) ops) callee call pc w refs ifs) f)
      (runAtom (TapeInvocation.relative origin (MountedRelease.atBase (hostFor tx idx input v.layout.1) i.directory origin)) invoke os ifs pc st op) := by
  let sh := TransactionFields.shape tx
  let ops := PresentedExecution.handlers s cells (TransactionArm.extra sh) (handlers sh s)
  let host := hostFor tx idx input v.layout.1
  cases member with
  | verify arg =>
    obtain ⟨size,pins⟩ := ordinaryPins i refs os f st h tok
    have header := pins 0 (by simp)
    simp only [Nat.add_zero] at header
    dsimp only
    rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ 82 header (by decide),size]
    exact verifyRow i refs os f st host pc (origin+(pc-origin)) arg h positioned (pins 1 (by simp)) regions.rows
  | value op head args group =>
    by_cases programSize : op=.size ∧ args=[15]
    · obtain ⟨rfl,rfl⟩ := programSize
      exact sizeProgramAtom i regions (handlers sh s) callee call refs os f st h host v.layout.1 rfl auth program
        head pc len w ifs _ group tok
    · exact ordinaryAtom _ refs os f st _ op head args pc len w ifs _ ops callee call h positioned group tok
        regions.rows (fun eq sel => programSize ⟨eq,sel⟩)
  | numeric head k args group valid =>
    exact numericAtom _ refs os f st _ head k valid args pc len w ifs _ ops callee call h positioned group tok regions.arithmetic
  | product head k args group other selected size =>
    exact productAtom i regions (handlers sh s) callee call refs os f st h host head k args pc len w ifs _
      group other selected size positioned tok
  | vector head field tail tags group shape =>
    exact vectorAtom i regions (handlers sh s) callee call refs os f st h host rfl head field tail tags pc len w ifs _
      group shape positioned tok
  | path head a b mode packed sel group =>
    exact pathAtom i regions (handlers sh s) callee call refs os f st h host rfl v.layout.1 auth inputStream.1 inputStream.2
      head a b mode packed sel pc len w ifs _ group positioned tok
  | chain head a b stop packed count tags group extent =>
    exact chainAtom i regions (handlers sh s) callee call refs os f st h host rfl head a b stop packed count tags pc len w ifs _
      group extent positioned tok
  | slice head args shape =>
    exact sliceAtom i regions (handlers sh s) callee call refs os f st h host v.layout.1 rfl auth program
      head args pc len w ifs _ shape positioned tok
  | joinBits head x y shift out group =>
    exact joinBitsAtom i regions (handlers sh s) callee call refs os f st h host head x y shift out pc len w ifs _
      group positioned tok
  | join head count tags group extent =>
    exact joinAtom i regions (handlers sh s) callee call refs os f st h host head count tags pc len w ifs _ group extent positioned tok
  | reduction head lhs rhs flags group =>
    exact reductionAtom i regions (handlers sh s) callee call refs os f st h host head lhs rhs flags pc len w ifs _ group positioned tok
  | digits head hi lo off group =>
    exact digitsAtom i regions (handlers sh s) callee call refs os f st h _ head hi lo off pc len w ifs _
      group positioned tok
  | encoding head k args group lo hi width =>
    exact WalkEncoding.scannedAtom i ops callee call refs os f st h regions _ head k args pc len w ifs _ positioned group lo hi width tok
  | hash256 head sel group =>
    exact doubleHashAtom i regions (handlers sh s) callee call refs os f st h host rfl
      head sel pc len w ifs _ group positioned tok
  | equal head rhs group =>
    exact WalkEqual.atomStep i ops callee call refs os f st h _ head rhs pc len w ifs _ positioned group tok
      regions.meter regions.arithmetic
  | namedCurve id =>
    exact namedCurveAtom s tx idx refs os i context f st h _ id pc len w ifs _ callee call tok
      (fun slot borrow => (regions.transaction slot borrow).1)
  | schnorr head key sig msg group =>
    exact schnorrAtom s tx idx refs os i context f st h host (fun _ _ _ _ => rfl)
      head key sig msg pc len w ifs _ callee call group tok positioned (fun slot borrow =>
        ⟨(regions.transaction slot borrow).1,regions.store slot borrow⟩) regions.meter
  | wideCurve width fields big =>
    exact wideCurveAtom s tx refs os i f st h _ width fields big pc len w ifs _ callee call tok
  | explicitCurve width fields positive fit extent =>
    exact explicitCurveAtom s tx idx refs os i context f st h host rfl width fields
      positive fit extent pc len w ifs _ callee call tok (fun slot borrow => (regions.transaction slot borrow).1) regions.meter
  | argument head group =>
    exact argumentAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h host
      head pc len w ifs _ group tok regions.payload regions.meter
  | constant head b rest group plain =>
    exact constantAtom i (handlers sh s) callee call refs os f st h host head b rest pc len w ifs _
      group tok plain regions.payload regions.meter
  | special head id group valid =>
    exact specialAtom i (handlers sh s) callee call refs os f st h host head id pc len w ifs _
      group tok valid regions.payload regions.meter
  | readNumber head compact group =>
    exact readNumberAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h _ head
      compact pc len w ifs _ group tok regions.payload regions.meter
  | reserved head argument packed =>
    exact reservedAtom i (handlers sh s) callee call refs os f st h _ head argument pc len w ifs _ packed tok
  | read head width family =>
    exact readAtom i v.layout.1 auth inputStream.1 inputStream.2 (handlers sh s) callee call refs os f st h _ head width
      pc len w ifs _ family tok regions.payload
  | transaction covered =>
    exact transactionStep s tx idx input selected v.layout.1 i context auth
      callee origin call invoke refs os f st h pc len w ifs _ start positioned tok covered regions.transaction
  | bank dst kind id age =>
    exact namedBankAtom _ ops callee call refs os f st h pc len w ifs dst kind id age positioned tok
      regions.store regions.meter

private theorem coveredAt {v : Funded} (covered : DataProgram v)
    (nested : Bool) (origin : Nat) (os : List Nat) (pc : Nat) (op : Atom)
    (located : AtomPath.Located (v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin))
      nested origin os pc op) : Covered op := by
  cases nested with
  | false =>
    obtain ⟨body,scanned,leaf⟩ := located
    exact covered.1 body scanned _ _ _ leaf
  | true =>
    obtain ⟨wire,inDir,r,read,_,_,_,where_⟩ := located
    exact covered.2 (origin,wire) inDir r read _ _ _ where_

/-- A call can update the store and invoke a routine, but only ordinary
instructions consult the position of the current body. -/
private theorem callOffset (host : ReleaseMachine.Host) (d : Directory) (origin : Nat)
    (invoke : Invoke ReleaseMachine.State) (os : List Nat) (ifs pc : Nat) (st : ReleaseMachine.State) (op : Atom)
    (kind : (∃ dir,op=.call dir) ∨ ∃ b,op=.batch b) :
    runAtom (TapeInvocation.relative origin (MountedRelease.atBase host d origin)) invoke os ifs pc st op =
      runAtom (MountedRelease.effects host d) invoke os ifs pc st op := by
  rcases kind with ⟨dir,rfl⟩ | ⟨batch,rfl⟩ <;>
    simp only [runAtom,runDirect,callEffects,TapeInvocation.relative,MountedRelease.atBase]


theorem data_instructions (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (selected : tx.inputs[idx.toNat]?=some input) (s : PresentedFrame.Shape)
    (stream : Bytes) (v : Funded) (parsed : DirectoryPosition.parse (v.layout.1.program.map UInt8.toFin)=some v.layout.2)
    (inputStream : v.layout.1.stream=stream ∧ stream.length<2^64) (covered : DataProgram v) : InstructionAgreement tx idx input s stream v := by
  intro ad fits defs authenticated reported routines ordinary
  let t := TransactionFields.shape tx
  let ext := TransactionArm.extra t
  let d := v.layout.2.1.materialize (v.layout.1.program.map UInt8.toFin)
  let i : Input s ext := ⟨ad,d,stream,fits,Context tx idx,none⟩
  let regions := BorrowedRegions.main i rfl
  let host := hostFor tx idx input v.layout.1
  let e := MountedRelease.effects host d
  let arms := mountedArms s ext (handlers t s)
  let step := dataStep s tx idx input selected v i rfl regions authenticated reported.input inputStream
  let operations := fun (fuel : Nat) (nested : Bool) (origin : Nat) =>
    Operations i arms nested origin (TapeWalk.invoke (ports s ext) arms fuel)
      (TapeInvocation.relative origin (MountedRelease.atBase host d origin)) (ReleaseControl.invokeFuel e defs fuel)
  have build (fuel : Nat) (nested : Bool) (origin : Nat)
      (leaf : ∀ n, fuel=n+1 → ∀ span ∈ v.layout.2.1.routines, operations n true span.start) :
      operations fuel nested origin := by
    constructor
    intro refs os f st h pc len w op ifs depth span _ located positioned tok
    rcases coveredAt covered nested origin os pc op located with data | kind
    · exact step nested origin _ _ refs os f st h pc len w ifs op span positioned tok data
    have calls := runCalls i rfl (handlers t s) host v.layout.1.program
      v.layout.2.1 v.layout.2.2 rfl reported parsed defs routines ordinary
      nested fuel refs os f st h pc len w ifs op kind depth tok leaf
    rw [callOffset host d origin _ os ifs pc st op kind]
    exact calls
  have all (fuel : Nat) : ∀ nested origin, operations fuel nested origin := by
    induction fuel with
    | zero => exact fun nested origin => build 0 nested origin (fun n h => by contradiction)
    | succ n ih =>
      intro nested origin
      apply build
      intro m h span _
      cases h
      exact ih true span.start
  exact all defs.length false v.layout.2.1.main.start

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
