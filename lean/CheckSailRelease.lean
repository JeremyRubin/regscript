import RegScript.ReleaseInterpreter
import VerifierBankLayout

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

end

#print axioms deque_run
run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
