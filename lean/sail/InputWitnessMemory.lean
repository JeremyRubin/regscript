import InputWitnessSelect
import InputPrefixMemory

/-! The witness array, host context and balance must survive the public
  clears, the saved registers and the two decoded program stores. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}
variable {annex : Option (List UInt8)}
variable {b addr size : Nat} {data : List UInt8}

theorem FrameWrites.trans {z : RAM} (last : FrameWrites base a z) (first : FrameWrites base z m) :
    FrameWrites base a m := fun i away => (last i away).trans (first i away)

theorem FrameWrites.refl (base : Nat) (m : RAM) : FrameWrites base m m := fun _ _ => rfl

/-- Separation from the locations written before the host call. -/
structure StableInput (r : Registers) (base addr size : Nat) : Prop where
  stack : addr+size ≤ base ∨ base+512 ≤ addr
  output : OutsideOutput r addr size
  error : addr+size ≤ r 10+3068 ∨ r 10+3072 ≤ addr

theorem StableInput.keep (h : StableInput r base addr size) (top : base+464 = frame r)
    (same : FrameWrites base a (initialized m r)) (i : Nat) (lo : addr ≤ i) (hi : i < addr+size) :
    a i = m i := by
  obtain ⟨stack, out, err⟩ := h
  unfold OutsideOutput at out
  exact (same i (by omega)).trans (initialized_keep r m i (by omega) (by omega) (by omega))

theorem StableInput.read (h : StableInput r base addr size) (top : base+464 = frame r)
    (same : FrameWrites base a (initialized m r)) (p n : Nat)
    (lo : addr ≤ p) (hi : p+n ≤ addr+size) : readLE a n p = readLE m n p :=
  read_same n p fun i l u => h.keep top same i (by omega) (by omega)

theorem StableInput.span (h : StableInput r base p data.length)
    (top : base+464 = frame r) (same : FrameWrites base a (initialized m r))
    (input : AuthSpan domain base p data.length data m) :
    AuthSpan domain base p data.length data a := by
  refine { input with bytes := ?_ }
  intro i b eq
  have : i < data.length := (List.getElem?_eq_some_iff.mp eq).choose
  exact (h.read top same (p + i) 1 (by omega) (by omega)).trans (input.bytes i b eq)

theorem StableInput.item (h : StableInput r base (r 12) (16 * r 13))
    (top : base+464 = frame r) (same : FrameWrites base a (initialized m r))
    (lo : r 12 ≤ addr) (hi : addr+16 ≤ r 12 + 16 * r 13)
    (item : WitnessItem domain m addr p n) : WitnessItem domain a addr p n :=
  item.keep fun i l u => h.keep top same i (by omega) (by omega)

theorem AnnexItem.keep (extra : AnnexItem domain m r p annex)
    (h : StableInput r base (r 12) (16 * r 13))
    (top : base+464 = frame r) (same : FrameWrites base a (initialized m r)) :
    AnnexItem domain a r p annex := by
  cases annex with
  | none => exact extra
  | some data =>
    have := extra.1
    exact ⟨extra.1, h.item top same (by omega) (by omega) extra.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
