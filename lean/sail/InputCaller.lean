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
  stack : ∀ k, base ≤ k → k < base+544 → (k < base+64 ∨ base+424 ≤ k) → a k = m k
  workspace : ∀ k, p ≤ k → k < p+4080 → (k < p+16 ∨ p+4046 ≤ k) → a k = m k

theorem CallerMemory.trans (first : CallerMemory base p m a) (next : CallerMemory base p a z) :
    CallerMemory base p m z :=
  ⟨fun k lo hi live => (next.stack k lo hi live).trans (first.stack k lo hi live),
    fun k lo hi live => (next.workspace k lo hi live).trans (first.workspace k lo hi live)⟩

theorem PooledStack.keep (h : PooledStack domain base r m)
    (same : ∀ k, base+440 ≤ k → k < base+544 → a k = m k)
    (zero : ZeroReceipt r a) : PooledStack domain base r a := by
  have top : base+496 = frame r := h.input.top
  refine {h with
    input := h.input.keep (fun k lo hi => same k lo (by omega))
    cleared := zero
    saved := ?_}
  obtain ⟨ra, fp, s1, _⟩ := h.saved
  have spill (n : Nat) (hi : n ≤ 40) :
      readLE a 8 (frame r+n) = readLE m 8 (frame r+n) :=
    read_same _ _ fun k l u => same k (by omega) (by omega)
  exact ⟨(spill 40 (by decide)).trans ra, (spill 32 (by decide)).trans fp,
    (spill 24 (by decide)).trans s1, trivial⟩

theorem PooledFrame.keep (h : PooledFrame domain base r m)
    (same : ∀ k, base ≤ k → k < base+544 → (k < base+64 ∨ base+424 ≤ k) → a k = m k)
    (zero : ZeroReceipt r a) : PooledFrame domain base r a :=
  ⟨h.toPooledStack.keep (fun k lo hi => same k (by omega) hi (by omega)) zero,
    (read_same _ _ fun k lo hi => same k (by omega) (by omega) (by omega)).trans h.output⟩

theorem CallerMemory.finish (kept : CallerMemory base p m a)
    (ptr : readLE m 8 (base+32) = p) (data : Resident domain base p m) :
    readLE a 8 (base+32) = p ∧ Resident domain base p a ∧
    workspaceOK a p = workspaceOK m p := by
  have same (n len : Nat) (hi : n+len ≤ 4080) (out : n+len ≤ 16 ∨ 4046 ≤ n) :
      readLE a len (p+n) = readLE m len (p+n) :=
    read_same _ _ fun k l u => kept.workspace k (by omega) (by omega) (by omega)
  refine ⟨(read_same _ _ fun k lo hi => kept.stack k (by omega) (by omega) (by omega)).trans ptr,
    {data with overflow := (same 4072 8 (by decide) (by decide)).trans data.overflow
               external := (same 0 8 (by decide) (by decide)).trans data.external}, ?_⟩
  unfold workspaceOK
  rw [same 4048 4 (by decide) (by decide)]

structure Separate (base p width owner size : Nat) : Prop where
  room : 22576 ≤ base
  workspace : p+(4080+15*width) ≤ base-22576-execStackDepth ∨ base+544 ≤ p
  allocation : bankBase p width owner+size ≤ base ∨ base+544 ≤ bankBase p width owner
  fresh : owner = 0 ∨ owner+size ≤ p ∨ p+4080 ≤ owner

theorem Separate.caller (space : Separate base p width owner size)
    (sp : w 2 = base) (machine : w 10 = base+64)
    (kept : CallerBytes (dequeView w) p width owner size m a) : CallerMemory base p m a := by
  obtain ⟨room, gap, allocation, fresh⟩ := space
  have stack : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  have arg : dequeView w 10 = base+64 := machine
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
