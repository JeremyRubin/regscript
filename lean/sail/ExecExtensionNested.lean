import ExecExtensionWord

/-! TRIM and TXGET spill the same four registers. Each reserves
another 48 bytes below its frame for the shared numeric reader. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Nested

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}


def slots (size : Nat) : List (Nat × Nat) := [(1,size-8), (8,size-16), (9,size-24), (18,size-32)]
def base (v : Registers) (size : Nat) := v 2 - size
def saved (v : Registers) (size : Nat) (m : RAM) :=
  applyStores (Spill.saves v (base v size) (slots size)) m

structure Stack (domain : Nat → Prop) (v : Registers) (size pc : Nat) : Prop where
  link : v 1 = address pc
  room : size + 48 ≤ v 2
  sizeOK : 32 ≤ size
  mapped : Mapped domain (size+48) (base v size-48)

theorem Stack.top (h : Stack domain v size pc) : base v size+size = v 2 :=
  Nat.sub_add_cancel (by have := h.room; omega)

theorem Stack.range (h : Stack domain v size pc) {n i : Nat}
    (lo : base v size-48 ≤ i) (hi : i+n ≤ v 2) : Mapped domain n i :=
  fun k left right => h.mapped k (by omega) (by have := h.room; have := h.top; omega)

theorem slots.inside (ok : 32 ≤ size) :
    ∀ x ∈ slots size, size-32 ≤ x.2 ∧ x.2+8 ≤ size := by
  simp [slots]
  omega

theorem saved.keep {k : Nat} (ok : 32 ≤ size) (room : size ≤ v 2)
    (away : k < base v size + (size-32) ∨ v 2 ≤ k) : saved v size m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside ok x present
  unfold base at *
  omega

structure Frame (domain : Nat → Prop) (v w : Registers) (size pc : Nat) (a : RAM) : Prop where
  stack : Stack domain v size pc
  sp : w 2 = base v size
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ (slots size).map Prod.fst → w i = v i
  stored : ∀ x ∈ slots size, readLE a 8 (base v size+x.2) = v x.1

theorem enter (h : Stack domain v size pc) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (push : ∀ op w, runSegment (loadLinked text 0) op 5 start w =
      let f := op.plus (w 2) (2^64-size)
      Spill.save op w f (.tail (address (start+5)) (put w 2 f)) (slots size)) :
    Link.AtPC text domain s (fuel+5) (start+5) (put v 2 (base v size)) (saved v size m) ∧
      Frame domain v (put v 2 (base v size)) size pc (saved v size m) := by
  have := h.top
  have := h.room
  have := h.sizeOK
  have := hit.fits 2 (by decide)
  have sp : rv.plus (v 2) (2^64-size) = base v size := by simp only [rv,add]; omega
  refine ⟨?_, h, rfl, fun _ _ ne _ => if_neg ne,
    hit.saved (size := size) (by simp [slots]) (fun x hx => (slots.inside h.sizeOK x hx).2)
      (by simp [slots]; omega)⟩
  apply hit.then_segment image (by decide)
  rw [push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := size) (by omega) (fun x hx => (slots.inside h.sizeOK x hx).2)
    (Link.Reaches.tail _ _ _ _)

theorem Frame.put (h : Frame domain v w size pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ (slots size).map Prod.fst) :
    Frame domain v (RV64.put w i x) size pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; simp [slots,volatile] at ok
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet,outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

theorem Frame.keep (h : Frame domain v w size pc m) (regs : Restores w t)
    (same : ∀ i, v 2-32 ≤ i → i < v 2 → a i = m i) : Frame domain v t size pc a := by
  have := h.stack.top
  have := h.stack.sizeOK
  refine ⟨h.stack,(regs 2 (by decide) rfl).trans h.sp,?_,?_⟩
  · exact fun i quiet sp outside =>
      (regs i (by rintro rfl; simp [slots] at outside) quiet).trans (h.fixed i quiet sp outside)
  intro x mem
  have := slots.inside h.stack.sizeOK x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w size pc m)
    (pop : Link.Epilogue (loadLinked text 0) start size (slots size)) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (fits : v 2 < 2^64) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+6) pc t m := by
  have := h.stack.top
  refine pop.run image hit (by rw [h.sp,h.stack.top]) fits h.stack.link
    (by simp [slots]) (by simp [slots]) (by simp [slots]) h.fixed ?_
  intro x mem
  have := slots.inside h.stack.sizeOK x mem
  rw [h.sp]
  exact ⟨this.2, h.stack.range (by omega) (by omega), h.stored x mem⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Nested
