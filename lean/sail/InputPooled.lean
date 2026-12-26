import WalkExecStackBounds
import VerifierInput
import InputPrefixMemoryOutput

/-! On the pooled path verify_input writes to a temporary just below
  the outer three saves. Those saves must still be readable on return. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper p : Nat} {valid : Bool}
open Verifier Verifier.Pooled

variable {r : Registers}

theorem Published.spills (post : Published m a base (frame r+4) ok)
    (top : base+464 = frame r) (saved : consistent (restoreReads r) m) :
    consistent (restoreReads r) a := by
  obtain ⟨ra, fp, s1, _⟩ := saved
  have same (i : Nat) (lo : 24 ≤ i) :
      readLE a 8 (frame r + i) = readLE m 8 (frame r + i) :=
    read_same _ _ fun k low _ => post.keep k (by omega) (.inr (.inr (.inr (by omega))))
  exact ⟨(same 40 (by decide)).trans ra, (same 32 (by decide)).trans fp,
    (same 24 (by decide)).trans s1, trivial⟩

structure PooledStack (domain : Nat → Prop) (base : Nat) (r : Registers) (m : RAM) : Prop where
  input : Stack domain base (args r) 21 m
  caller : Caller r
  dest : Destinations r
  regs : ∀ i, r i < 2^64
  saved : consistent (restoreReads r) m
  mapped : Mapped domain 44 (frame r+4)
  apart : r 16 = 0 ∨ r 16+20 ≤ r 15 ∨ r 15+4 ≤ r 16
  receiptSafe : r 16 = 0 ∨ r 16+20 ≤ base - inputStackDepth ∨ base+512 ≤ r 16
  cleared : ZeroReceipt r m

theorem PooledStack.retain (h : PooledStack domain base r m)
    (same : ∀ k, (k < base-16 ∨ base+464 ≤ k) → a k = m k) : ZeroReceipt r a := by
  have := h.receiptSafe
  exact h.cleared.keep fun live k lo hi => same k (by omega)

structure PooledFrame (domain : Nat → Prop) (base : Nat) (r : Registers) (m : RAM) : Prop
    extends PooledStack domain base r m where
  output : readLE m 8 (base+16) = frame r+4

theorem PooledStack.keep (h : PooledStack domain base r m)
    (same : ∀ k, base+448 ≤ k → k < base+512 → a k = m k)
    (zero : ZeroReceipt r a) : PooledStack domain base r a := by
  have top : base+464 = frame r := h.input.top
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
    (same : ∀ k, base ≤ k → k < base+512 → (k < base+80 ∨ base+432 ≤ k) → a k = m k)
    (zero : ZeroReceipt r a) : PooledFrame domain base r a :=
  ⟨h.toPooledStack.keep (fun k lo hi => same k (by omega) hi (by omega)) zero,
    (read_same _ _ fun k lo hi => same k (by omega) (by omega) (by omega)).trans h.output⟩

theorem argsFit (caller : Caller r) (regs : ∀ i, r i < 2^64) (i : Nat) : args r i < 2^64 := by
  simp only [args, Verifier.Pooled.pushed, put]
  have := caller.top
  have := caller.stack
  have := regs i
  have := regs 15
  have := regs 16
  have : address 21 < 2^64 := by decide
  repeat' split
  all_goals omega

theorem PooledFrame.resume (frameOK : PooledFrame domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+209) w m)
    (fixed : Fixed base (args r) w) (result : w 10 = valid.toNat)
    (workspace : readLE m 8 (base+48) = p) (resident : Resident domain base p m) :
    let ok := workspaceOK m p && valid
    ∃ t u a, Link.Runs text (fuel+39) s t ∧ Ready t u (ptr 21) ∧ Covers t a domain ∧
      Preserved (args r) u ∧ u 10 = ok.toNat ∧ consistent (restoreReads r) a ∧
      Published m a base (frame r+4) ok := by
  have top : base+464 = frame r := frameOK.input.top
  have := frameOK.caller.top
  have := frameOK.caller.stack
  have safe : Output base (frame r+4) := fun _ => ⟨by omega, .inr (by omega)⟩
  obtain ⟨u, a, kept, bit, copy, t, run, ready, ram⟩ :=
    input_finish.run verifier_image hit frameOK.input fixed (argsFit frameOK.caller frameOK.regs)
      result workspace resident frameOK.output safe
  exact ⟨t, u, a, run, ready, ram, kept, bit, copy.spills top frameOK.saved, copy⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
