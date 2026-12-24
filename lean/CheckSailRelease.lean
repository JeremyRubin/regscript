import RegScript.ReleaseInterpreter
import VerifierFirstCall
import VerifierReserved
import VerifierMetered
import WalkExecArgCost
import WalkExecArgReject
import WalkExecTarget
import WalkExecCalleeReplay

/-! Instantiate the standalone Sail proofs with the same services and
  main result as the Lake release build. The input condition includes
  every early exit and all complete scans that can stop before dispatch. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

noncomputable section

private theorem restrictFresh {domain safe fresh : Nat → Prop} {v caller : Registers}
    {s : Cpu} {m : RAM} {workspace pc slots width : Nat} {dir : ReleaseControl.Directory} {ok : Bool}
    (run : FinishedPaths text domain s v caller pc m routineScanSite workspace slots width dir safe ok)
    (narrow : ∀ p, fresh p → safe p) :
    FinishedPaths text domain s v caller pc m routineScanSite workspace slots width dir fresh ok := by
  unfold FinishedPaths at *
  cases plan : backing dir slots width with
  | resident => rw [plan] at run; exact run
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents fits back t ready ram same value
    have next := resume p contents fits back t ready ram same value
    dsimp only at next
    split
    · rename_i null
      rw [if_pos null] at next
      exact next
    rename_i live
    rw [if_neg live] at next
    exact fun h => next (narrow p h)

private theorem noWork (host : ReleaseMachine.Host) (state : ReleaseMachine.State)
    (zero : state.remaining = 0) :
    (ReleaseInterpreter.effects host).debit 1 state = none := by
  change Option.map Prod.snd (ReleaseMachine.debit 1 state) = none
  simp [ReleaseMachine.debit, zero]

theorem deque_run {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (separate : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (counters : StreamCounters (dequeView caller) m length pos) (remaining : length = pos + stream.length)
    (closed : ∀ dir, preflightDecision program work = .inr dir →
      dir.main = [] ∨ ReleaseDirectory.parse program = some (dir, work.remaining.toNat)) :
    let v := dequeView caller
    let accepted := (ReleaseInterpreter.run host program stream work.remaining.toNat).isSome
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        match preflightDecision program work with
        | .inl _ => CallerResult text domain back caller pc a accepted
        | .inr dir => FinishedPaths text domain back v caller pc a routineScanSite workspace
            slots width dir (fun p => FreshProgram v p (storageBytes dir) (caller 11) program.length)
            accepted) s := by
  apply (deque_main entry ram input space data).map
  intro back run
  cases decision : preflightDecision program work with
  | inl ok =>
    have out := run.compare exec_finish input space (by simp [decision]) counters remaining
      ReleaseInterpreter.effects host
    unfold ClosedResult at out
    rw [decision] at out
    exact out
  | inr d =>
    by_cases empty : d.main = []
    · have out := run.compare exec_finish input space (by simp [decision, empty]) counters remaining
        ReleaseInterpreter.effects host
      unfold ClosedResult at out
      rw [decision] at out
      obtain ⟨_, writes, result⟩ := out
      exact ⟨_, writes, restrictFresh result (fun _ h => h.1)⟩
    exact run.noWork exec_finish walk_debit input space separate decision empty
      ((closed d decision).resolve_left empty) ReleaseInterpreter.effects noWork host stream

/- Use the actual release services for every literal debit and write.
    The invoked routine is downstream of this result. -/
open ReleaseBatch in
theorem release_literals {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m : RAM}
    {pc backPC fuel workspace width p len : Nat} {id arity : UInt8}
    {work : CSource.Charge.Work} {calls : UInt32} {bs rest banks : Bytes}
    {values : List Bytes} {st : ReleaseMachine.State}
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (args : Batch.Arguments text domain s batchId w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (host : ReleaseMachine.Host) (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (ords : List Nat) (ifs : Nat) :
    let effects := ReleaseControl.callEffects (ReleaseInterpreter.effects host) invoke ords ifs
    Link.ThroughMoves text domain
      (ArgPost text domain batchId v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s :=
  batch_literals visit entry space state args read
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ positive limit capacity

/-- The services used when the release interpreter starts main. -/
def mainEffects (host : ReleaseMachine.Host) (program : List UInt8) (dir : ReleaseControl.Directory)
    (defs : List ReleaseControl.Routine) : ReleaseBatch.Effects ReleaseMachine.State :=
  let e := (ReleaseInterpreter.effects {host with program}).located dir
  ReleaseControl.callEffects e (ReleaseControl.invoke e defs) [] 0

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_first_literals {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width first cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs wire rest stream : Bytes} {values : List Bytes}
    {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}
    (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (ready : ReleaseControl.definitionsUsing ReleaseControl.frame dir =
      some (ReleaseControl.Definitions.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        Recorded (dequeView caller) 0 a defs ∧
        FirstCallPaths text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width batchId program dir dataAddress rodata work cost calls defn.peak
          b id bs first wire.length rest stream values (mainEffects host program dir defs)) s :=
  deque_first_literals entry ram input space header apart sep decision parsed initial base ready
    head kind funded inputs body summary read ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ capacity

private theorem releaseDispatch (host : ReleaseMachine.Host) (dir : ReleaseControl.Directory) :
    UnitDispatch ((ReleaseInterpreter.effects host).located dir) := by
  intro st
  change ((ReleaseMachine.debit 1 st).map Prod.snd).map
    (fun s => {s with dispatched := s.dispatched+1}) = _
  unfold ReleaseMachine.debit
  split <;> split <;> first | rfl | omega

/- A funded header with no work left to execute the callee.
    The threshold includes the additional BATCH record charge. -/
open ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_short_call {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs rest stream : Bytes} {values : List Bytes}
    (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (short : work.remaining.toNat ≤ firstCost cost b values) :
    ReleaseInterpreter.run host program stream work.remaining.toNat = none ∧
      Link.ThroughFills text domain (fun back =>
        ∃ a, ReturnedCall text domain back (dequeView caller) caller pc a routineScanSite
          workspace slots width program dir dataAddress rodata false) s := by
  obtain ⟨defs, first, wire, defn, ready, body, summary, compiled⟩ :=
    preflightDecision.target decision parsed inputs
  have effects : LiteralEffects (mainEffects host program dir defs) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have exhausted := (effects.firstBalance (stream := stream) parsed inputs read funded).exhausted short
  have positiveBody := routine_nonempty parsed body
  have dispatch := releaseDispatch {host with program} dir
  have failed := dispatch.reject (id := id) summary compiled positiveBody exhausted
  refine ⟨preflightDecision.rejectRecord decision parsed ready head kind funded inputs read
    ReleaseInterpreter.effects host dispatch failed, ?_⟩
  have run := release_first_literals (stream := stream) host entry ram input space header apart sep
    decision parsed initial base ready head kind funded inputs body summary read capacity
  exact run.map fun _ ⟨a, _, _, paths⟩ =>
    ⟨a, paths.reject funded exec_finish walk_debit input.toDequeCaller positiveBody exhausted⟩

private theorem releaseVerify (host : ReleaseMachine.Host) (dir : ReleaseControl.Directory) :
    VerifyEffects ((ReleaseInterpreter.effects host).located dir) := by
  intro ords pos sel st clean
  change (do
    let (_, u) ← (do
      let xs ← ReleaseMachine.source ords.head? sel
      ReleaseMachine.debit (VM.units xs.length)
      guard (ReleaseWords.truth xs) : ReleaseMachine.Op Unit) {st with code := []}
    guard u.code.isEmpty
    return u) = _
  simp only [bind, StateT.bind, SourceOp.value.release, verifyCost]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, ReleaseMachine.debit]
    cases ReleaseWords.truth xs <;> by_cases enough : VM.units xs.length ≤ st.remaining <;>
      simp [enough, guard, failure, pure, StateT.failure, StateT.pure, meteredCost, clean]

private theorem releaseReserved (host : ReleaseMachine.Host) (dir : ReleaseControl.Directory) :
    ReservedEffects ((ReleaseInterpreter.effects host).located dir) := by
  intro ords pos b x st op
  rcases op with rfl|rfl <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_reserved {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos n : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (ops : ReservedList dir.main n) (remaining : length = pos + stream.length)
    (host : ReleaseMachine.Host) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length
            dataAddress rodata.length)
          (ReleaseInterpreter.run host program stream
            work.remaining.toNat).isSome) s :=
  deque_reserved entry ram input space header apart stack decision base counters ops remaining
    ReleaseInterpreter.effects host (releaseDispatch _ _) (releaseReserved _ _)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_metered {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos cost ticks : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+72) = 0)
    (ops : MeteredRange Tests.immediate [] 0 dir.main cost ticks)
    (remaining : length = pos + stream.length)
    (host : ReleaseMachine.Host) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length
            dataAddress rodata.length)
          (ReleaseInterpreter.run host program stream
            work.remaining.toNat).isSome) s :=
  deque_metered entry ram input space header apart stack decision base counters outer ops remaining
    ReleaseInterpreter.effects host
      ⟨fun _ _ => rfl, fun _ => rfl, releaseReserved _ _, releaseVerify _ _, fun _ _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_sources {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+72) = 0)
    (inactive : readLE m 1 (dequeView caller 10+73) = 0)
    (gap : workspace+workspaceSize slots width ≤ dequeView caller 2-704 ∨
      dequeView caller 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (ops : SourceRange (initialTest dir) [] 0 dir.main)
    (remaining : length = pos + stream.length)
    (host : ReleaseMachine.Host) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshSources domain v p dir (caller 11) program.length
            dataAddress rodata.length workspace slots width)
          (ReleaseInterpreter.run host program stream
            work.remaining.toNat).isSome) s :=
  deque_sources entry ram input space header apart stack decision base counters outer
    inactive gap endPtr ops remaining
    ReleaseInterpreter.effects host
      ⟨fun _ _ => rfl, fun _ => rfl, releaseReserved _ _, releaseVerify _ _, fun _ _ _ => rfl⟩

private theorem releaseSingle (host : ReleaseMachine.Host) (dir : ReleaseControl.Directory) :
    SingleEffects ((ReleaseInterpreter.effects host).located dir) := by
  refine ⟨releaseDispatch host dir, releaseReserved host dir, ?_, ?_, ?_⟩
  · intro i ords pos b x st op
    rcases op with rfl|rfl <;> rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  exact fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

open ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_reserved_call {domain : Nat → Prop} {caller : Registers} {s : Cpu} {m : RAM}
    {workspace pc slots width length pos cost n j : Nat}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    {program bs wire rest stream : Bytes} {b id arity : UInt8} {values : List Bytes}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program
      dataAddress rodata work workspace)
    (arena : ArenaSpace domain (dequeView caller) workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (space : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos) (remaining : length = pos + stream.length)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (selected : dir.routines[id.toNat]? = some wire)
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (host : ReleaseMachine.Host) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, ReturnedCall text domain back (dequeView caller) caller pc a routineScanSite
        workspace slots width program dir dataAddress rodata
        (ReleaseInterpreter.run host program stream
          work.remaining.toNat).isSome) s :=
  deque_reserved_call entry ram input arena header apart sep space decision parsed base counters
    remaining head kind funded inputs read capacity selected ops suffix ReleaseInterpreter.effects
    host (releaseSingle _ _)

end

#print axioms release_sources
#print axioms release_metered
#print axioms release_reserved_call
#print axioms release_reserved
#print axioms release_short_call
#print axioms release_first_literals
#print axioms release_literals
#print axioms deque_run
run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
