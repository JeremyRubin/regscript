import WalkExecEmptyResult

/-! Complete the empty-main case from the original program and
  stream. Successful allocations must not overlap the stack or
  machine. Failure returns directly without a free call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {length pos : Nat}

def EmptyPaths (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site workspace slots width : Nat)
    (dir : ReleaseControl.Directory) (ok : Bool) :=
  match backing dir slots width with
  | .resident => Finishing text domain s v caller pc site 0 ok
  | .allocate zero =>
    ThroughAllocation text domain s (clearLengths m workspace) site (storageBytes dir) zero
      fun p _ back => if p = 0 then
        CallerResult text domain back caller pc (allocationError (clearLengths m workspace) workspace) false
      else OutsideDeque v p (storageBytes dir) → Finishing text domain back v caller pc site p ok

theorem StoragePaths.empty
    (paths : StoragePaths text domain s v caller pc m site start workspace slots width dir)
    (code : ExecFinish text site start)
    (input : DequeInput domain v caller pc a program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (decision : preflightDecision program work = .inr dir) (empty : dir.main = [])
    (stream : StreamCounters v (clearLengths m workspace) length pos) :
    EmptyPaths text domain s v caller pc m site workspace slots width dir (decide (pos = length)) := by
  obtain ⟨_, _, _, parsed, _⟩ := preflightDecision.complete decision
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have offset := (slices parsed).last
  rw [empty, List.length_nil, Nat.add_zero] at offset
  have := input.endPtr
  have := input.wireSafe.1
  have fits : caller 11+dir.starts.1 < 2^64 := by omega
  have away : caller 11+dir.starts.1 ≤ v 2-256 ∨ v 2+22576 ≤ caller 11+dir.starts.1 := by omega
  unfold StoragePaths at paths
  unfold EmptyPaths
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at paths
    exact toFirst.empty paths code input.toDequeCaller space small empty stream fits away
  | allocate zero =>
    rw [plan] at paths
    obtain ⟨_, _, hit, call, resume⟩ := paths
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound back t ready ram same value
    have out := resume p contents bound back t ready ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    intro fresh
    have := fresh.2
    apply (out fresh).empty code input.toDequeCaller space small empty _ fits away
    exact stream.keep (fun k lo hi => allocationRAM.outside (by omega))

theorem MainEntry.empty
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (code : ExecFinish text site start)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (decision : preflightDecision program work = .inr dir) (empty : dir.main = [])
    (stream : StreamCounters v m length pos) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      EmptyPaths text domain s v caller pc a site workspace slots width dir (decide (pos = length)) := by
  unfold MainEntry at run
  rw [decision] at run
  obtain ⟨_, writes, _, _, paths⟩ := run
  exact ⟨_, writes, paths.empty code input space decision empty
    (stream.scanned input.toDequeCaller writes space)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
