import WalkExecFunded

/-! Run from deque entry through the first funded dispatch. Keep
  the null allocation return distinct from all handler continuations. -/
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

variable {calls : UInt32} {cost : Nat} {b : UInt8} {bs : List UInt8}

def AfterStorage (text : List Nat) (domain : Nat → Prop) (s : Cpu) (caller : Registers)
    (pc : Nat) (m : RAM) (site workspace slots width : Nat) (dir : ReleaseControl.Directory)
    (safe : Nat → Prop) (post : Cpu → RAM → Nat → Nat → Prop) :=
  match backing dir slots width with
  | .resident => post s (clearLengths m workspace) 0 (residentBase workspace width)
  | .allocate zero =>
    ThroughAllocation text domain s (clearLengths m workspace) (caller 10) site (storageBytes dir) zero
      fun p a back => if p = 0 then
        CallerResult text domain back caller pc (allocationError (clearLengths m workspace) workspace) false
      else safe p → post back a p p

def DispatchPaths (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace slots width : Nat) (dir : ReleaseControl.Directory)
    (n addr len : Nat) (b : UInt8) (bs : List UInt8) (work : Work) (calls : UInt32) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshMain v p (storageBytes dir) (caller 11) n addr len)
    (fun back a owner storage =>
      AtFirstHandler text domain back v caller pc a site start workspace owner storage dir b bs work calls)

theorem bodyCost.funded (funded : cost < work.remaining.toNat) :
    (bodyCost work cost).remaining.toNat ≠ 0 := by
  have := work.remaining.toNat_lt
  have cast : cost.toUInt32.toNat = cost :=
    UInt32.toNat_ofNat_of_lt' (by change cost < 2^32; omega)
  have le : cost.toUInt32 ≤ work.remaining := by rw [UInt32.le_iff_toNat_le, cast]; omega
  simp only [bodyCost, UInt32.toNat_sub_of_le _ _ le, cast]
  omega

theorem MainEntry.funded
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (code : Headers text bytes addr start)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir) (head : dir.main = b::bs)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (funded : cost < work.remaining.toNat)
    (initial : readLE m 4 (v 10+24) = calls.toNat) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      RuntimeDirectory domain v a program (caller 11) addr bytes dir ∧
      (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir =
        some (ReleaseControl.Definitions.ready defs) → Recorded v 0 a defs) ∧
      DispatchPaths text domain s v caller pc a site start workspace slots width dir
        program.length addr bytes.length b bs (bodyCost work cost) calls := by
  unfold MainEntry at run
  rw [decision] at run
  obtain ⟨a, writes, data, records, paths⟩ := run
  have prepared := data.prepareMain writes input space apart parsed (Nat.le_of_lt funded) initial
  have normal := firstPending decision head
  have funds := bodyCost.funded funded
  refine ⟨a, writes, data, records, ?_⟩
  unfold StoragePaths at paths
  unfold DispatchPaths AfterStorage
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at paths
    exact toFirst.funded paths code input.toDequeCaller space apart prepared parsed head normal funds
  | allocate zero =>
    rw [plan] at paths
    obtain ⟨_, _, hit, call, resume⟩ := paths
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound clear back t ready ram same value
    have out := resume p contents bound clear back t ready ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    intro fresh
    exact (out fresh.program.1).funded code input.toDequeCaller space apart
      (prepared.allocate parsed fresh) parsed head normal funds

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
