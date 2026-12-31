import RegScript.Nano.Fresh.Admission
import RegScript.Nano.Mounted.Directory

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MountedSeed
open MountedScan PresentedExecution OperandFrame DirectorySpans

abbrev scan (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.scanned s 64 RawSpend.cells (workspace extra)
abbrev store (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.store s 64 RawSpend.cells (workspace extra)

def initial (plan : Plan) (stream : Bytes) (paid : PooledEntry.Receipt) : ReleaseMachine.State :=
  { banks := ReleaseInterpreter.initialBanks plan.banks
    ages := List.replicate (plan.materialize []).cursorBanks.length 0
    stream, remaining := paid.remaining.toNat }

/-- The four observable meter lanes, decoded store, stream cursor and
overflow flag at the first instruction, including early SUCCESS. -/
structure Initially (s : PresentedFrame.Shape) (extra : Nat) (plan : Plan) (stream : Bytes)
    (paid : PooledEntry.Receipt) (g : Frame (Machine s RawSpend.cells extra)) : Prop where
  values : StoreHolds (StoreFrame.store 64 RawSpend.cells) ((store s extra).get g) (initial plan stream paid)
  fits : StoreFrame.fits 64 RawSpend.cells (initial plan stream paid)
  meter : (PresentedWalk.counters s 64 RawSpend.cells (workspace extra)).get g =
    fun i => (ExecMeter.encode ⟨paid.remaining,0,0,0⟩).getLsbD i.val
  position : (PresentedWalk.streamPosition s 64 RawSpend.cells (workspace extra)).get g=(fun _ => false)
  overflow : g (PresentedWalk.zero s 64 RawSpend.cells (workspace extra))=false
  ages : StoreFrame.Ages 64 RawSpend.cells ((store s extra).get g) (initial plan stream paid).ages

private theorem receiptBits (v : Frame 65) (paid : PooledEntry.Receipt)
    (ok : EntryProgram.unpack (CandidateProbe.bits v)=some paid) :
    PresentedWalk.initialCounters v = fun i => (ExecMeter.encode ⟨paid.remaining,0,0,0⟩).getLsbD i.val := by
  let raw := CandidateProbe.bits v
  change EntryProgram.unpack raw=some paid at ok
  unfold EntryProgram.unpack at ok
  split at ok <;> first | contradiction | cases ok
  have bits : ExecMeter.encode ⟨⟨raw.extractLsb' 0 32⟩,0,0,0⟩ = (raw.extractLsb' 0 32).setWidth 128 := by
    unfold ExecMeter.encode
    bv_normalize
  rw [bits]
  funext i
  by_cases low : i.val<32
  · simp [PresentedWalk.initialCounters,low,i.isLt]
    exact (CandidateProbe.bits_at v ⟨i.val,by omega⟩).symm
  · simp [PresentedWalk.initialCounters,BitVec.getLsbD_extractLsb',low,i.isLt]

private theorem metered (bs cs : Nat) (v : Frame (StoreFrame.size bs cs)) (slots : Frame 128) (st : ReleaseMachine.State)
    (h : StoreHolds (StoreFrame.store bs cs) v st) :
    StoreHolds (StoreFrame.store bs cs) ((StoreFrame.counters bs cs).put v slots) st := by
  apply StoreFrame.after_counters _ _ _ _ _ h
  intro j off
  cases cell : (StoreFrame.counters bs cs).localPin j with
  | none => simp [Layout.put,cell]
  | some i =>
    have pin := (StoreFrame.counters bs cs).pin_read j i cell
    rw [←StoreFrame.counterResult_pin] at pin
    rw [←pin,(StoreFrame.counterResult bs cs).read_pin] at off
    contradiction

private theorem path (sc : Layout b m) (host : Layout c b) (a : Layout d c) (p : Layout k d) (f : Frame m) :
    (sc.inside (host.inside (a.inside p))).get f=p.get ((host.inside a).get (sc.get f)) := rfl

section
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity
  ScanMachine.caller PresentedAdmission.directory DirectoryMachine.words DirectoryMachine.bytes

theorem start (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (Machine s RawSpend.cells extra))
    (a : Frame (PresentedAdmission.size s)) (live : Bytes) (plan : Plan) (cost : Nat) (stream : Bytes)
    (paid : PooledEntry.Receipt) (early : Bool)
    (ready : MountedDirectory.Result s a (plan.materialize (live.map UInt8.toFin)) ((scan s extra).get f) early)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s a) (plan,cost))
    (funded : EntryProgram.unpack (CandidateProbe.bits ((PresentedAdmission.receipt s).get a))=some paid)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 RawSpend.cells).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false) :
    ∃ g, run ((fresh s RawSpend.cells extra).seq (PresentedWalk.seed s 64 RawSpend.cells (workspace extra))) f=some g ∧
      MountedDirectory.Result s a (plan.materialize (live.map UInt8.toFin)) ((scan s extra).get g) early ∧
      Initially s extra plan stream paid g := by
  let sc := scan s extra
  let st := store s extra
  let w := workspace extra
  have dir := (path sc (PresentedScan.host s) (PresentedScan.admission s) (PresentedAdmission.directory s) f).trans
    (congrArg (PresentedAdmission.directory s).get ready.2)
  change (PresentedWalk.directory s 64 RawSpend.cells w).get f=_ at dir
  have actual : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header
      (DirectoryMachine.state _ ((PresentedWalk.directory s 64 RawSpend.cells w).get f)) (plan,cost) := by
    rw [dir];exact report
  obtain ⟨installed,ran,same,holds⟩ := PresentedExecution.installed s extra f _ plan cost parsed stream paid.remaining.toNat actual empty
  obtain ⟨g,seeded,kept,storeSet,counterSet,pos,high⟩ := PresentedWalk.seed_eq s 64 RawSpend.cells w installed
  change sc.get installed=sc.get f at same
  change sc.get g=sc.get installed at kept
  have rep : MountedDirectory.Result s a (plan.materialize (live.map UInt8.toFin)) (sc.get g) early := by
    rw [kept,same];exact ready
  have receipt : (PresentedWalk.receipt s 64 RawSpend.cells w).get installed=(PresentedAdmission.receipt s).get a := by
    change (PresentedAdmission.receipt s).get ((PresentedScan.retained s).get (sc.get installed))=_
    rw [same,ready.2]
  have source : ReleaseDirectory.parse live=some (plan.materialize (live.map UInt8.toFin),cost) := by
    have eq := DirectorySpans.parse_eq (live.map UInt8.toFin)
    rw [←DirectoryPosition.parse_eq,parsed] at eq
    exact eq.symm
  refine ⟨g,by rw [run,ran,Option.bind_some,seeded],rep,?_,PresentedExecution.fresh_fits _ _ _ parsed stream paid.remaining.toNat,?_,pos,high,?_⟩
  · rw [show st.get g=_ from storeSet]
    have initialized := ArithmeticCall.preservedStore holds (initial plan stream paid) rfl rfl
    let slots := PresentedWalk.initialCounters ((PresentedWalk.receipt s 64 RawSpend.cells w).get installed)
    apply StoreFrame.after_ages _ _ _ _ _ (metered _ _ _ slots _ initialized)
    intro j off
    rw [Layout.put,off]
  · rw [counterSet,receipt];exact receiptBits _ _ funded
  · apply StoreFrame.Ages.zero _ _ _ _ (DirectorySpans.facts source).cursors
    rw [show st.get g=_ from storeSet,Layout.get_put]

end
end RegScript.NanoBase.MountedSeed
