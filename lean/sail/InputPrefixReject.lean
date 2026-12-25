import InputPrefixRejectGate
import InputPrefixRejectLinked
import InputWitness

/-! The first two witness items can fail before verify_input saves its
  registers. On that direct return the pooled wrapper still consumes
  the remaining balance and leaves the supplied receipt cleared. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {r : Registers}
  {base len bytes : Nat} {refs : Pointers}
  {control : List UInt8} {annex : Option (List UInt8)} {ticks : UInt32}

theorem PooledBounds.badSizes (h : PooledBounds domain base r)
    (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (input : Witness domain base r m refs len bytes control annex ticks)
    (bad : ¬ (1 + itemSize len ≤ 4000000 ∧ bytes ≤ 4000000 ∧ r 14 ≤ 4000000)) :
    Rejected domain s r := by
  have fits := argsFit h.call.toCaller h.regs
  have before := input.keep h.top (FrameWrites.refl base _)
  obtain ⟨_, _, enter, entry, covered⟩ := input_pooled_prefix.enter verifier_image ready ram h.call
  have output : args r 16 ≠ 0 := by change frame r+4 ≠ 0; omega
  have slot : Mapped domain 8 (args r 11+24) :=
    fun k lo hi => before.host k (by change r 11+24 ≤ k at lo; omega) hi
  obtain ⟨_, _, hit, same⟩ :=
    input_prefix.rejectSizes verifier_image entry covered h.call.inputs output before.workspace
      before.verifier before.extra.count before.items slot before.target before.nonnull
      h.call.provided (fits 14) before.first before.program bad
  obtain ⟨_, ⟨_, returned, resume, data⟩, kept, bit⟩ :=
    input_prefix_reject.run verifier_image hit same (pc := 21) rfl (fits 1)
  have mapped : Mapped domain 44 (frame r+4) := by
    have := h.top
    exact fun k lo hi => h.stack k (by omega) (by omega)
  obtain ⟨z, regs, done, final, abi, result, mem⟩ :=
    pooled_commit resume data h.call.toCaller h.call.destinations (h.call.stack_saved m) kept
      (.inl bit) mapped
  rw [bit] at mem
  exact ⟨_, z, regs, _, (enter.append returned).append done, final, abi, result.trans bit, mem,
    balance_value r (initialized m r) 0 h.apart, (initialized_output m r).failed⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
