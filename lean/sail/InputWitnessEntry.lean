import InputWitnessCount
import InputWitnessLinked
import InputPrefixLinked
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
  top : base+496 = frame r
  stack : Mapped domain 544 base
  apart : r 16 = 0 ∨ r 16+20 ≤ r 15 ∨ r 15+4 ≤ r 16
  receiptSafe : r 16 = 0 ∨ r 16+20 ≤ base-23280 ∨ base+544 ≤ r 16

structure AtLoop (domain : Nat → Prop) (s : Cpu) (base : Nat) (r w : Registers)
    (callback total : Nat) (m : RAM) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel (inputBase+71) w m
  frame : PooledStack domain base r m
  fixed : Fixed base (args r) w
  live : WitnessArgs (args r) w callback
  high : w 7 = 0x3d1000
  cap : w 14 = 4000000
  sum : w 8 = total

theorem PooledBounds.fits (h : PooledBounds domain base r) (i : Nat) : args r i < 2^64 := by
  simp only [args, Verifier.Pooled.pushed, put]
  have := h.call.toCaller.top
  have := h.call.stack
  have := h.regs i
  have := h.regs 15
  have := h.regs 16
  have : address 21 < 2^64 := by decide
  repeat' split
  all_goals omega

theorem PooledBounds.saved (h : PooledBounds domain base r)
    (stack : Stack domain base (args r) 21 a)
    (saved : consistent (restoreReads r) (initialized m r))
    (same : FrameWrites base a (initialized m r)) :
    PooledStack domain base r a := by
  have := h.top
  refine ⟨stack, h.call.toCaller, h.call.destinations, h.regs, ?_,
    fun k lo hi => h.stack k (by omega) (by omega), h.apart, h.receiptSafe, ?_⟩
  case refine_2 =>
    have := h.receiptSafe
    exact (initialized_output m r).keep fun live k lo hi => same k (by omega)
  obtain ⟨ra, fp, s1, _⟩ := saved
  have spill (i : Nat) : readLE a 8 (frame r + i) = readLE (initialized m r) 8 (frame r + i) :=
    read_same _ _ fun k lo _ => same k (by omega)
  exact ⟨(spill 40).trans ra, (spill 32).trans fp, (spill 24).trans s1, trivial⟩

theorem PooledBounds.enter (h : PooledBounds domain base r)
    (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (inputs : PrefixInput domain (initialized m r) (args r) stream len wire bytes callback) :
    let total := 1 + itemSize len + itemSize (r 14)
    if 4000000 < total then Rejected domain s r
    else ∃ w a, FrameWrites base a (initialized m r) ∧ AtLoop domain s base r w callback total a := by
  obtain ⟨_, w, hit, regs, saved⟩ :=
    input_pooled_prefix.run input_prefix verifier_image ready ram h.call inputs
  obtain ⟨stack, live, fields, high, cap, sum, fuel, next⟩ :=
    count_code.run verifier_image hit regs h.fits (pc := 21) rfl
      (fun k lo hi => h.stack k lo (by omega)) h.top inputs.partial inputs.transmitted
  have same : FrameWrites base (spillRAM (initialized m r) base w) (initialized m r) :=
    spillRAM.keep
  have frame := h.saved stack saved same
  dsimp only
  have width : args r 14 = r 14 := rfl
  generalize subtotalRegs w (args r 14) = v at live fields high cap sum next
  rw [width] at sum next
  split
  · rename_i large
    rw [if_pos large] at next
    exact frame.reject next live
  rename_i small
  rw [if_neg small] at next
  exact ⟨_, _, same, ⟨_, next⟩, frame, live, fields, high, cap, sum⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
