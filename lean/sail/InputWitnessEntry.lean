import InputWitnessCount
import InputWitnessLinked
import InputPrefixLinked
import InputPrefixRejectLinked
import InputPrefixPooled
import InputDebitReturn

/-! From the public pooled entry to the first descriptor loop test.
  The frame and live argument facts come from the executed prefix. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}

structure PooledBounds (domain : Nat → Prop) (base : Nat) (r : Registers) : Prop where
  call : Call r
  regs : ∀ i, r i < 2^64
  top : base+464 = frame r
  stack : Mapped domain 512 base
  apart : r 16 = 0 ∨ r 16+20 ≤ r 15 ∨ r 15+4 ≤ r 16
  receiptSafe : r 16 = 0 ∨ r 16+20 ≤ base - inputStackDepth ∨ base+512 ≤ r 16

structure AtLoop (domain : Nat → Prop) (s : Cpu) (base : Nat) (r w : Registers)
    (callback total : Nat) (m : RAM) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel (inputBase+63) w m
  frame : PooledStack domain base r m
  fixed : Fixed base (args r) w
  live : WitnessArgs (args r) w callback
  high : w 7 = 0x3d1000
  cap : w 14 = 4000000
  sum : w 29 = total

theorem PooledBounds.saved (h : PooledBounds domain base r)
    (stack : Stack domain base (args r) 21 a)
    (saved : consistent (restoreReads r) (initialized m r))
    (same : FrameWrites base a (initialized m r)) :
    PooledStack domain base r a := by
  have := h.top
  have zero : ZeroReceipt r a := by
    have := h.receiptSafe
    exact (initialized_output m r).keep fun live k lo hi => same k (by omega)
  refine ⟨stack, h.call.toCaller, h.call.destinations, h.regs, ?_,
    fun k lo hi => h.stack k (by omega) (by omega), h.apart, h.receiptSafe, zero⟩
  obtain ⟨ra, fp, s1, _⟩ := saved
  have spill (i : Nat) : readLE a 8 (frame r + i) = readLE (initialized m r) 8 (frame r + i) :=
    read_same _ _ fun k lo _ => same k (by omega)
  exact ⟨(spill 40).trans ra, (spill 32).trans fp, (spill 24).trans s1, trivial⟩

theorem PooledBounds.early (h : PooledBounds domain base r)
    (fail : PrefixFailure text domain s inputBase (args r) (initialized m r)) :
    Rejected domain s r := by
  have fits := argsFit h.call.toCaller h.regs
  obtain ⟨_, _, hit, same⟩ := fail
  obtain ⟨_, ⟨_, returned, resume, data⟩, kept, bit⟩ :=
    input_prefix_reject.run verifier_image hit same (pc := 21) rfl (fits 1)
  have mapped : Mapped domain 44 (frame r+4) := by
    have := h.top
    exact fun k lo hi => h.stack k (by omega) (by omega)
  obtain ⟨z, regs, done, final, abi, result, mem⟩ :=
    pooled_commit resume data h.call.toCaller h.call.destinations (h.call.stack_saved m) kept
      (.inl bit) mapped
  rw [bit] at mem
  exact ⟨_, z, regs, _, returned.append done, final, abi, result.trans bit, mem,
    balance_value r (initialized m r) 0 h.apart, (initialized_output m r).failed⟩

theorem PooledBounds.enter (h : PooledBounds domain base r)
    (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (inputs : PrefixInput domain (initialized m r) (args r) stream len wire bytes callback) :
    let total := 1 + itemSize len + itemSize (r 14)
    if 4000000 < total then Rejected domain s r
    else ∃ w a, FrameWrites base a (initialized m r) ∧ AtLoop domain s base r w callback total a := by
  obtain ⟨_, w, hit, regs, saved⟩ :=
    input_pooled_prefix.run input_prefix verifier_image ready ram h.call inputs
  have step := count_code.run verifier_image hit regs (argsFit h.call.toCaller h.regs)
    (pc := 21) rfl (fun k lo hi => h.stack k lo (by omega)) h.top inputs.partial inputs.transmitted
  have width : args r 14 = r 14 := rfl
  dsimp only at step ⊢
  rw [width] at step
  split at step
  · rename_i large
    rw [if_pos large]
    exact h.early step
  rename_i small
  rw [if_neg small]
  obtain ⟨stack, live, fields, high, cap, sum, fuel, next⟩ := step
  have same : FrameWrites base (spillRAM (initialized m r) base (subtotalRegs w (r 14)))
      (initialized m r) := spillRAM.keep
  exact ⟨_, _, same, ⟨_, next⟩, h.saved stack saved same, live, fields, high, cap, sum⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
