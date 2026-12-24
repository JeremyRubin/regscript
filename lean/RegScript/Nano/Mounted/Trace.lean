import RegScript.Nano.Storage.CursorStore
import RegScript.Nano.Mounted.Execution
import RegScript.Nano.Control.TapeBytes
import RegScript.Nano.Program.TraceScope

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open TapeWalk TapeRefinement CursorState CandidateProbe OperandFrame PresentedExecution MountedScan ReleaseControl

private abbrev cs := RawSpend.cells
abbrev M (s : PresentedFrame.Shape) (extra : Nat) := PresentedExecution.Machine s cs extra
abbrev ports (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.pins s 64 cs (workspace extra)

structure Input (s : PresentedFrame.Shape) (extra : Nat) where
  admission : Frame (PresentedAdmission.size s)
  directory : Directory
  stream : Bytes
  streamSize : stream.length=s.stream
  context : Frame extra → CSource.Sighash.Cache → VM.Domain → Prop
  borrowed : Option (Layout 8 (M s extra))

def streamAt (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra)) :=
  (bits ((ports s extra).streamPosition.get f)).toNat

structure State (i : Input s extra) (f : Frame (M s extra)) (st : ReleaseMachine.State) : Prop where
  record : ∃ early, ScanDefinitions.decision i.directory=some early ∧
    MountedDirectory.Result s i.admission i.directory ((MountedSeed.scan s extra).get f) early
  values : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get f) st
  fits : StoreFrame.fits 64 cs st
  counters : (PresentedWalk.counters s 64 cs (workspace extra)).get f=fun j => (ExecMeter.encode (ExecMeter.ofState st)).getLsbD j.val
  room : st.remaining<2^32
  atStream : streamAt s extra f≤i.stream.length
  stream : st.stream=i.stream.drop (streamAt s extra f)
  context : i.context ((PresentedExecution.extension s cs extra).get f) st.cache st.curve
  overflow : f (PresentedWalk.zero s 64 cs (workspace extra))=false
  ages : StoreFrame.Ages 64 cs ((MountedSeed.store s extra).get f) st.ages
  count : st.ages.length=i.directory.cursorBanks.length

def holds (i : Input s extra) : Relation (M s extra) ReleaseMachine.State := fun refs os f st =>
  State i f st ∧ Bindings (ports s extra) refs os f ∧ Scoped (ports s extra) i.borrowed refs

private theorem zeroBits (n : Nat) : bits (fun _ : Fin n => false)=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bits_at _ ⟨j,h⟩];simp

theorem start (i : Input s extra) (p : DirectorySpans.Plan) (paid : PooledEntry.Receipt) (f : Frame (M s extra))
    (early : Bool) (scan : ScanDefinitions.decision i.directory=some early)
    (ready : MountedDirectory.Result s i.admission i.directory ((MountedSeed.scan s extra).get f) early)
    (banks : i.directory.banks=p.banks)
    (initial : MountedSeed.Initially s extra p i.stream paid f)
    (context : i.context ((PresentedExecution.extension s cs extra).get f) (MountedSeed.initial p i.stream paid).cache (MountedSeed.initial p i.stream paid).curve) :
    holds i [] [] f (MountedSeed.initial p i.stream paid) := by
  have position : streamAt s extra f=0 := by
    change (bits ((PresentedWalk.streamPosition s 64 cs (workspace extra)).get f)).toNat=0
    rw [initial.position,zeroBits];rfl
  refine ⟨⟨⟨early,scan,ready⟩,initial.values,initial.fits,?_,paid.remaining.toNat_lt,?_,?_,context,initial.overflow,initial.ages,?_⟩,.nil f,Scoped.nil _ _⟩
  · simpa [MountedSeed.initial,ExecMeter.ofState] using initial.meter
  · rw [position];omega
  · rw [position,List.drop_zero];rfl
  · simp only [MountedSeed.initial,List.length_replicate,ReleaseDirectory.Directory.cursorBanks,banks,DirectorySpans.Plan.materialize]

theorem exhausted (i : Input s extra) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i [] [] f st) : TapeInvocation.readWord f (ports s extra).streamPosition.pin=s.stream ↔ st.stream.isEmpty=true := by
  change streamAt s extra f=s.stream ↔ _
  rw [h.1.stream,←i.streamSize]
  have room := h.1.atStream
  simp
  omega

private theorem move (i : Input s extra) (f g : Frame (M s extra)) (st : ReleaseMachine.State) (h : State i f st)
    (scan : (MountedSeed.scan s extra).get g=(MountedSeed.scan s extra).get f)
    (store : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) st)
    (counts : (PresentedWalk.counters s 64 cs (workspace extra)).get g=(PresentedWalk.counters s 64 cs (workspace extra)).get f)
    (cursor : (ports s extra).streamPosition.get g=(ports s extra).streamPosition.get f)
    (crypto : (PresentedWalk.extension s 64 cs (workspace extra)).get g=(PresentedWalk.extension s 64 cs (workspace extra)).get f)
    (ages : (StoreFrame.ageFile 64 cs).get ((MountedSeed.store s extra).get g)=
      (StoreFrame.ageFile 64 cs).get ((MountedSeed.store s extra).get f))
    (guard : g (PresentedWalk.zero s 64 cs (workspace extra))=f (PresentedWalk.zero s 64 cs (workspace extra))) :
    State i g st := by
  have at_ : streamAt s extra g=streamAt s extra f := congrArg (fun b => (bits b).toNat) cursor
  have ext : (PresentedExecution.extension s cs extra).get g=(PresentedExecution.extension s cs extra).get f :=
    congrArg (fun v => (Product.right _ extra).get v) crypto
  exact ⟨scan ▸ h.record,store,h.fits,counts.trans h.counters,h.room,at_ ▸ h.atStream,at_ ▸ h.stream,ext ▸ h.context,guard.trans h.overflow,h.ages.keep ages,h.count⟩

set_option maxHeartbeats 700000 in
theorem seek (i : Input s extra) (refs : Ordinals (M s extra)) (os : List Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (origin pc len : Nat) :
    let p := ports s extra
    ∃ g, ControlBranch.eval (TapeWalk.seek p origin pc len refs) f=some g ∧ holds i refs os g st ∧ Positioned p origin pc len os g := by
  let p := ports s extra
  let w := workspace extra
  let g := updated p origin pc len refs f
  obtain ⟨ran,cursor⟩ := positioned p (MountedCursor.separate s 64 cs w) refs os f h.2.1 origin pc len
  have free {k} (l : Layout k (M s extra)) (off : Free p l) : l.get g=l.get f := unchanged p l off origin pc len refs f
  have zero := congrFun (free _ (MountedCursor.guardFree s 64 cs w)) 0
  change g ((MountedCursor.guardSlot s 64 cs w).pin 0)=f ((MountedCursor.guardSlot s 64 cs w).pin 0) at zero
  rw [MountedCursor.guardPin] at zero
  have kept := free _ (MountedCursor.ages s 64 cs w)
  rw [Layout.inside_get,Layout.inside_get] at kept
  exact ⟨g,ran,⟨move i f g st h.1 (free _ (MountedCursor.scanned s 64 cs w))
    (MountedCursor.operandStore s 64 cs w origin pc len refs f st h.1.values) (free _ (MountedCursor.counters s 64 cs w))
    (free _ (MountedCursor.stream s 64 cs w)) (free _ (MountedCursor.external s 64 cs w)) kept zero,
    h.2.1.seek origin pc len refs,h.2.2⟩,cursor⟩

private theorem keep (a : Layout k m) (b : Layout j m) (off : before a b) (f : Frame m) (v : Frame j) :
    a.get (b.put f v)=a.get f := by funext i;simp only [Layout.put,Layout.get,off i]

attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity
  ScanMachine.caller PresentedAdmission.directory StoreFrame.size

private theorem loopViews (s : PresentedFrame.Shape) (bs cs w : Nat) (slot : Fin RoutineDepth.repeatLimit)
    (f : Frame (PresentedWalk.size s bs cs w)) (v : Frame 8) :
    let g := (PresentedWalk.loopIndex s bs cs w slot).put f v
    (PresentedWalk.scanned s bs cs w).get g=(PresentedWalk.scanned s bs cs w).get f ∧
    (PresentedWalk.store s bs cs w).get g=(PresentedWalk.store s bs cs w).get f ∧
    (PresentedWalk.streamPosition s bs cs w).get g=(PresentedWalk.streamPosition s bs cs w).get f ∧
    (PresentedWalk.extension s bs cs w).get g=(PresentedWalk.extension s bs cs w).get f ∧
    g (PresentedWalk.zero s bs cs w)=f (PresentedWalk.zero s bs cs w) := by
  let off := 162+8*slot.val
  let cell := PresentedWalk.loopIndex s bs cs w slot
  have bound : off+8≤162+8*RoutineDepth.repeatLimit := by have := slot.isLt;dsimp [off];omega
  let g := cell.put f v
  have get {k} (l : Layout k (PresentedWalk.size s bs cs w)) (apart : before l cell) : l.get g=l.get f := keep l cell apart f v
  have zero := congrFun (get (MountedCursor.guardSlot s bs cs w)
    (PresentedWalk.controlField_before s bs cs w 161 off 1 8 (by decide) bound (by dsimp [off];omega))) 0
  change g ((MountedCursor.guardSlot s bs cs w).pin 0)=f ((MountedCursor.guardSlot s bs cs w).pin 0) at zero
  rw [MountedCursor.guardPin] at zero
  exact ⟨get _ (PresentedWalk.scanned_controlField s bs cs w off 8 bound),
    get _ (before_symm cell _ (PresentedWalk.controlField_store s bs cs w off 8 bound)),
    get _ (PresentedWalk.controlField_before s bs cs w 96 off 64 8 (by decide) bound (by dsimp [off];omega)),
    get _ (before_symm cell _ (PresentedWalk.controlField_extension s bs cs w off 8 bound)),zero⟩

set_option allowUnsafeReducibility true
attribute [local irreducible] MeteredCall.Size PresentedScan.size RawSpend.cells
  PresentedWalk.loopIndex PresentedWalk.store PresentedWalk.scanned

theorem writeLoop (i : Input s extra) (refs : Ordinals (M s extra)) (os : List Nat) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (room : refs.length<RoutineDepth.repeatLimit) (v : Nat) (h : holds i refs os f st) :
    holds i refs os (((ports s extra).loopIndex ⟨refs.length,room⟩).put f (LoopOrdinal.encode v)) st := by
  let slot : Fin RoutineDepth.repeatLimit := ⟨refs.length,room⟩
  let g : Frame (M s extra) := (PresentedWalk.loopIndex s 64 cs (workspace extra) slot).put f (LoopOrdinal.encode v)
  obtain ⟨scan,store,stream,extension,zero⟩ := loopViews s 64 cs (workspace extra) slot f (LoopOrdinal.encode v)
  have values : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) st :=
    (congrArg (fun v => StoreHolds (StoreFrame.store 64 cs) v st) store).mpr h.1.values
  have moved := move i f g st h.1 scan values (congrArg (StoreFrame.counters 64 cs).get store) stream extension (congrArg (StoreFrame.ageFile 64 cs).get store) zero
  exact ⟨moved,h.2.1.write slot (Nat.le_refl _) (LoopOrdinal.encode v),h.2.2⟩

end RegScript.NanoBase.MountedTrace
