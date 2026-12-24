import WalkExecMoveBank
import WalkExecMainFinish
import WalkExecControlCode
import WalkExecResultWords

/-! Supply both source views to the main execution proof on
  every successful backing path. Preserve the null allocator result. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter
variable {p n count site start addr owner : Nat} {s : Cpu}
  {text bytes : List Nat} {contents : RAM} {zero : Bool} {calls : UInt32}
  {work : CSource.Charge.Work}
variable {initial : RAM} {budget : CSource.Charge.Work} {answer : Option ReleaseMachine.State}
  {length pos : Nat}

def SourceExecution (text : List Nat) (domain : Nat → Prop) (v caller : Registers)
    (pc site start : Nat) (program : List UInt8) (dir : ReleaseControl.Directory) (addr : Nat)
    (bytes : List Nat) (work : CSource.Charge.Work) (calls : UInt32)
    (workspace width length pos : Nat) (initial : RAM) (budget : CSource.Charge.Work)
    (answer : Option ReleaseMachine.State) :=
  ∀ {s a owner lengths storage},
    AtRange text domain s v caller pc site start owner program dir.routines.length addr bytes
      (mainReader dir) [] [] [] a work calls →
    CallRegisters v a workspace width (fun _ => []) →
    readLE a 2 (v 2+10056) = 0 →
    MoveBanks domain v a workspace width lengths storage (initialBanks dir.banks) →
    StreamCounters v a length pos → readLE a 1 (v 10+73) = 0 →
    (∀ k, v 10+28 ≤ k → k < v 10+36 → a k = initial k) →
    CallerBytes v workspace width owner (storageBytes dir) initial a →
    Link.ThroughMoves text domain (fun state =>
      ResultAtFree text domain state v caller pc site owner workspace width (storageBytes dir)
        initial budget answer) s

theorem ReadyMain.sources
    (ready : ReadyMain text domain s v caller pc m a site start owner workspace width
      dir program addr bytes work calls)
    (banks : MoveBanks domain v a workspace width lengths storage (initialBanks dir.banks))
    (stream : StreamCounters v (clearLengths m workspace) length pos)
    (outer : readLE (clearLengths m workspace) 1 (v 10+72) = 0)
    (inactive : readLE (clearLengths m workspace) 1 (v 10+73) = 0)
    (kept : CallerBytes v workspace width owner (storageBytes dir) initial a)
    (same : ∀ k, v 10 ≤ k → k < v 10+360 → a k = clearLengths m workspace k)
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → clearLengths m workspace k = initial k)
    (execute : SourceExecution text domain v caller pc site start program dir addr bytes work calls
      workspace width length pos initial budget answer) :
    Link.ThroughMoves text domain (fun state =>
      ResultAtFree text domain state v caller pc site owner workspace width (storageBytes dir)
        initial budget answer) s := by
  have agree (n : Nat) (small : n < 360) :
      readLE a 1 (v 10+n) = readLE (clearLengths m workspace) 1 (v 10+n) :=
    read_same _ _ (fun k lo hi => same k (by omega) (by omega))
  have live : LiveFrames v a (mainReader dir) [] [] :=
    ⟨rfl, ⟨ready.walk.2.driver.depth, ready.shared.loops, trivial, trivial,
      (agree 72 (by decide)).trans outer⟩, ready.shared.definition, rfl, by decide, by decide,
      fun ne => (ne rfl).elim⟩
  exact execute ⟨ready.walk, live⟩ ready.registers ready.preserve banks
    (stream.keep fun k lo hi => same k (by omega) (by omega)) ((agree 73 (by decide)).trans inactive)
    (fun k lo hi => (same k (by omega) (by omega)).trans (hash k lo hi)) kept

theorem WithRegisters.finishSources
    (run : WithRegisters text domain s v caller pc m site start workspace slots width dir
      program addr bytes work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (data : BankStorage v m dir.banks dir.bankBytes)
    (preserved : ∀ k, CallerByte v workspace width k → clearLengths m workspace k = initial k)
    (stream : StreamCounters v (clearLengths m workspace) length pos)
    (outer : readLE (clearLengths m workspace) 1 (v 10+72) = 0)
    (inactive : readLE (clearLengths m workspace) 1 (v 10+73) = 0)
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → clearLengths m workspace k = initial k)
    (execute : SourceExecution text domain v caller pc site start program dir addr bytes work calls
      workspace width length pos initial budget answer) :
    ResultPaths text domain s v caller pc m site workspace slots width dir
      (fun p => FreshSources domain v p dir (caller 11) program.length addr bytes.length
        workspace slots width) initial budget answer := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  unfold WithRegisters AfterStorage at run
  unfold ResultPaths AfterStorage
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    apply Link.ThroughFills.map run
    intro state ready
    exact ready.sources
      (firstRAM.residentMoveBanks data entry space parsed small plan ready.walk.2.budget.pool)
      stream outer inactive
      (fun k live _ => (live.ready small).trans (preserved k live))
      (fun _ lo hi => firstRAM.machine entry space small lo hi) hash execute
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound back t state ram same value
    have out := resume p contents bound back t state ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    intro fresh
    have := fresh.fresh.1.program.1.2
    apply Link.ThroughFills.map (out fresh.fresh)
    intro cpu ready
    refine ready.sources
      (firstRAM.allocatedMoveBanks data entry space parsed small plan live fresh ready.walk.2.budget.pool)
      stream outer inactive ?_ ?_ hash execute
    · intro k byte outside
      exact (byte.ready small).trans
        ((allocationRAM.outside (outside.resolve_left live)).trans (preserved k byte))
    intro k lo hi
    exact (firstRAM.machine entry space small lo hi).trans (allocationRAM.outside (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
