import InputPooled
import WalkExecFree

/-! From the deque ABI result to the external pooled caller. A failed
  deque or workspace check consumes the balance. A success commits the
  balance even when the receipt pointer is null. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p : Nat} {valid ok : Bool}

structure PooledResult (r : Registers) (m a : RAM) (base : Nat) (ok : Bool) : Prop where
  ticks : readLE a 4 (r 15) = if ok then readLE m 4 (base+100) else 0
  failed : ok = false → ZeroReceipt r a
  receipt : r 16 ≠ 0 → ok = true → ∀ i ∈ [0,4,8,12,16],
    readLE a 4 (r 16 + i) = readLE m 4 (base+96 + i)

theorem Published.commit (copy : Published m a base (frame r+4) ok)
    (h : PooledStack domain base r m)
    (separate : r 16 = 0 ∨ r 16+20 ≤ r 15 ∨ r 15+4 ≤ r 16) :
    PooledResult r m (updated r a ok.toNat) base ok := by
  have slot : frame r+4 ≠ 0 := by omega
  constructor
  · rw [balance_value _ _ _ separate, balance]
    cases ok
    · rfl
    exact copy.words slot rfl 4 (by decide)
  · intro no
    subst ok
    have zero : ZeroReceipt r a := h.retain fun k away => copy.keep k (by omega) (.inr (.inl rfl))
    exact zero.failed
  intro dest yes i mem
  subst ok
  exact (receipt_value dest (ok := 1) rfl a i mem).trans
    (by unfold field; rw [← Nat.add_assoc]; exact copy.words slot rfl i mem)

theorem PooledFrame.run (h : PooledFrame domain base r m)
    (deque : CallerResult text domain s w (inputBase+209) m valid)
    (fixed : Fixed base (args r) w)
    (workspace : readLE m 8 (base+48) = p) (resident : Resident domain base p m) :
    let ok := workspaceOK m p && valid
    ∃ fuel t regs a, Link.Runs text fuel s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = ok.toNat ∧ Covers t a domain ∧ PooledResult r m a base ok := by
  obtain ⟨fuel, w, held, verdict, hit⟩ := deque
  obtain ⟨t, u, a, run, entry, ram, keep, bit, saved, copy⟩ :=
    h.resume hit (fixed.preserved held) verdict workspace resident
  have bool : u 10 = 0 ∨ u 10 = 1 := by rw [bit]; cases workspaceOK m p <;> cases valid <;> decide
  obtain ⟨z, regs, done, ready, abi, result, mem⟩ :=
    pooled_commit entry ram h.caller h.dest saved keep bool h.mapped
  rw [bit] at mem
  exact ⟨_, z, regs, _, run.append done, ready, abi, result.trans bit, mem, copy.commit h.toPooledStack h.apart⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
