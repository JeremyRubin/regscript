import InputPublic
import WalkExecResultWords
import WalkDequeStart

/-! Identify the caller memory still needed after the deque returns.
  Exclude the entire Machine object, including the live result and the
  expired pointer to local deque storage. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w r : Registers}
  {base p width owner size : Nat}

structure CallerMemory (base p : Nat) (m a : RAM) : Prop where
  stack : ∀ k, base ≤ k → k < base+512 → (k < base+80 ∨ base+432 ≤ k) → a k = m k
  workspace : ∀ k, p ≤ k → k < p+3080 → (k < p+16 ∨ p+3066 ≤ k) → a k = m k

theorem CallerMemory.trans (first : CallerMemory base p m a) (next : CallerMemory base p a z) :
    CallerMemory base p m z :=
  ⟨fun k lo hi live => (next.stack k lo hi live).trans (first.stack k lo hi live),
    fun k lo hi live => (next.workspace k lo hi live).trans (first.workspace k lo hi live)⟩

theorem CallerMemory.finish (kept : CallerMemory base p m a)
    (ptr : readLE m 8 (base+48) = p) (data : Resident domain base p m) :
    readLE a 8 (base+48) = p ∧ Resident domain base p a ∧
    workspaceOK a p = workspaceOK m p := by
  have same (n len : Nat) (hi : n+len ≤ 3080) (out : n+len ≤ 16 ∨ 3066 ≤ n) :
      readLE a len (p+n) = readLE m len (p+n) :=
    read_same _ _ fun k l u => kept.workspace k (by omega) (by omega) (by omega)
  refine ⟨(read_same _ _ fun k lo hi => kept.stack k (by omega) (by omega) (by omega)).trans ptr,
    {data with external := (same 0 8 (by decide) (by decide)).trans data.external}, ?_⟩
  unfold workspaceOK
  rw [same 3068 4 (by decide) (by decide)]

structure Separate (base p width owner size : Nat) : Prop where
  room : 22576 ≤ base
  workspace : p+(3080+15*width) ≤ base-22576-execStackDepth ∨ base+512 ≤ p
  allocation : bankBase p width owner+size ≤ base ∨ base+512 ≤ bankBase p width owner
  fresh : owner = 0 ∨ owner+size ≤ p ∨ p+3080 ≤ owner

theorem Separate.caller (space : Separate base p width owner size)
    (sp : w 2 = base) (machine : w 10 = base+80)
    (kept : CallerBytes (dequeView w) p width owner size m a) : CallerMemory base p m a := by
  obtain ⟨room, gap, allocation, fresh⟩ := space
  have stack : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  have arg : dequeView w 10 = base+80 := machine
  constructor
  · intro k lo hi live
    exact kept k ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  intro k lo hi live
  refine kept k ⟨by omega, by omega, live, by omega⟩ ?_
  unfold bankBase residentBase
  split <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
