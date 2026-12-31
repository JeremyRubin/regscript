import WalkExecAllRoutineBody
import WalkExecAllRecordRun

/-! A routine shares the caller's RAM, registers, bank storage and
    enclosing control frames. Its program counter starts at its own
    code origin. At exhaustion the driver must test the suspended row. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

abbrev Main.child (e : Main) (first : Nat) (f : Suspended) (fs : List Suspended)
    (frames : List Saved) (callerRAM : RAM) : Main :=
  {e with activation := .routine first f fs frames callerRAM}

variable {e : Main} {first lengths storage cursor fee id : Nat} {f : Suspended}
  {fs : List Suspended} {frames : List Saved} {ids : List Nat} {a callerRAM : RAM}
  {wire : Bytes} {st : State} {s : Cpu} {work : Work} {calls : UInt32}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {defn : Routine}
  {svc : Link.Services}

theorem CallReady.routineScope
    (ready : CallReady e lengths storage cursor callerRAM (calleeReader f first wire.length)
      frames ids st a)
    (walk : AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (calleeReader f first wire.length)
      (f::fs) frames ids a work calls)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (row : (e.dir.starts.2.zip e.dir.routines)[id]? = some (first,wire))
    (depths : ∀ g ∈ fs, g.depth ≤ frames.length) :
    let child := e.child first f fs frames callerRAM
    child.live (invariant child (Cells child lengths storage)) (.root ids (ifs frames)) 0 wire st s := by
  let child := e.child first f fs frames callerRAM
  let k := Scope.root ids (ifs frames)
  have depth : f.depth = frames.length := ready.live.level
  have reader : k.reader child.activation child.dir 0 wire = calleeReader f first wire.length := by
    simp [Scope.reader, Scope.saved, child, Activation.origin, Activation.frames,
      calleeReader, k, depth]
  have head : (calleeReader f first wire.length).rest e.program = wire :=
    calleeReader.unread parsed row
  have more : (calleeReader f first wire.length).rest e.program ≠ [] := by
    rw [head]
    exact List.ne_nil_of_length_pos (routine_nonempty parsed row)
  have aligned : k.aligned child.activation := by
    refine ⟨rfl, ready.live.count, ?_⟩
    intro g mem
    cases List.mem_cons.mp mem with
    | inl same => subst g; exact Nat.le_of_eq depth
    | inr later => exact depths g later
  have live : LiveStream child cursor st.stream :=
    ⟨ready.remaining.size, ready.remaining.nonnull, ready.remaining.room,
      ready.remaining.payload, ready.remaining.safe⟩
  have fields := ready.metadata
  have metadata : Metadata child a st.curve st.cache :=
    ⟨⟨fields.active.curve, fields.active.fields⟩, fields.cache, fields.pointer, fields.table⟩
  have saved : ArgSaved child a callerRAM := ⟨ready.saved.mask, ready.saved.slot⟩
  change child.live (invariant child (Cells child lengths storage)) k 0 wire st s
  refine ⟨a,work,calls,cursor,
    ⟨?_,aligned,ready.bound,?_,ready.idle,ready.stream,live,ready.words,ready.kept,metadata⟩,
    trivial,ready.regs,saved,ready.banks.banks,ready.clean,ready.banks.fits,ready.banks.rows,
    ready.banks.backing,ready.banks.cursors⟩
  · rw [reader]
    exact walk.cursor more
  rw [reader]
  exact head

theorem RoutineEnd.ofScope {pos : Nat} (depth : f.depth = frames.length)
    (done : let child := e.child first f fs frames callerRAM
      child.live (invariant child (Cells child lengths storage))
        (.root ids (ifs frames)) pos [] st s) :
    RoutineEnd e lengths storage callerRAM f fs frames ids st s := by
  obtain ⟨m, work, calls, cursor, h, _, cells⟩ := done
  have fields := h.metadata
  have metadata : Metadata e m st.curve st.cache :=
    ⟨⟨fields.active.curve, fields.active.fields⟩, fields.cache, fields.pointer, fields.table⟩
  have live : LiveStream e cursor st.stream :=
    ⟨h.remaining.size, h.remaining.nonnull, h.remaining.room, h.remaining.payload, h.remaining.safe⟩
  have saved : ArgSaved (e.child first f fs frames callerRAM) m callerRAM := cells.«protected»
  exact ⟨m,work,calls,cursor,(Scope.root ids (ifs frames)).reader
      (.routine first f fs frames callerRAM) e.dir pos [],rfl,depth.symm,
    h.walk.returning (f := f) (fs := fs) rfl depth,h.walk.1.2,
    cells.regs,⟨cells.banks,cells.rows,cells.backing,cells.fits,cells.cursors⟩,
    ⟨saved.mask,saved.slot⟩,h.walk.2,h.idle,live,h.stream,h.kept,metadata,h.words,h.bound,cells.clean⟩

/-- A nested call resolves its own instruction origin independently of its caller. -/
theorem invokeFuel_callee (n : Nat) :
    invokeFuel (effects.callee id) defs n = invokeFuel effects defs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ordinals branches index input
    rw [invokeFuel, invokeFuel, ih]
    rfl

theorem Steps.routineScope
    (rules : let child := e.child first f fs frames callerRAM
      Steps svc (child.model (invariant child (Cells child lengths storage)) (effects.callee id) defs))
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (row : (e.dir.starts.2.zip e.dir.routines)[id]? = some (first,wire))
    (compiled : routineUsing Extensions.reader e.dir (first,wire) = some defn)
    (admitted : Batch.admitted fs.length e.dir.routines.length ⟨ids.length, ifs frames⟩ defn.peak)
    (depths : ∀ g ∈ fs, g.depth ≤ frames.length)
    (ready : CallReady e lengths storage cursor callerRAM (calleeReader f first wire.length)
      frames ids st a)
    (walk : AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (calleeReader f first wire.length)
      (f::fs) frames ids a work calls) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (execList (effects.callee id)
        (invokeFuel effects defs (e.dir.routines.length-(fs.length+1))) ids (ifs frames) st defn.code)
      (RoutineEnd e lengths storage callerRAM f fs frames ids) := by
  have entry := ready.routineScope walk parsed row depths
  unfold routineUsing at compiled
  cases scan : ReleaseControl.scan e.dir (some first) wire Extensions.reader with
  | invalid | success => rw [scan] at compiled; contradiction
  | code code =>
    rw [scan] at compiled
    cases compiled
    have run := rules.scanned (k := .root ids (ifs frames)) (d := ⟨ids.length, ifs frames⟩)
      (inheritedCode scan admitted.2) rfl entry
    have closed := run.map (q := RoutineEnd e lengths storage callerRAM f fs frames ids)
      fun done => RoutineEnd.ofScope (first := first) (pos := wire.length) ready.live.level done
    unfold ServiceRun at closed ⊢
    dsimp only [Main.model, Main.child, Activation.stack, List.length_cons, Scope.ids, Scope.ifs] at closed ⊢
    rw [invokeFuel_callee] at closed
    exact closed

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
