import WalkSliceStore

/-! Infer a byte width directly for a byte slice. For a bit slice
  round up to the next byte, with one byte for an empty slice. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b : UInt8}

theorem byte_width (f b : UInt8) (bytes : 128 ≤ f.toNat) :
    rv.plus b.toNat 0 = usual f b := by
  rw [usual, ReleaseSliceFields.inferred, if_pos bytes]
  exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)

theorem bit_width (f b : UInt8) (bits : ¬ 128 ≤ f.toNat) (nonzero : b.toNat ≠ 0) :
    rv.right (rv.plus b.toNat 7) 3 = usual f b := by
  have := b.toNat_lt
  rw [usual, ReleaseSliceFields.inferred, if_neg bits,
    show rv.plus b.toNat 7 = b.toNat+7 from Nat.mod_eq_of_lt (by omega)]
  change (b.toNat+7) >>> 3 = max 1 ((b.toNat+7)/8)
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem Reader.first (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+60) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+472))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (short : w 9 = 48)
    (inferred : w 10 = usual f b) (field : w 12 = rv.signed 8 f.toNat) (data : w 11 = ptr)
    (borrow : Borrowed domain (layout.bottom v+8) ptr 3 a (f::x::b::bs)) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] (f::x::b::bs)) := by
  have next : Link.AtPC text domain s (fuel+4) (site+66) (index rv w x.toNat) a := by
    have := borrow.fits
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.first, data, show rv.plus ptr 1 = ptr+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 1 (by decide) x rfl) ?_
    have mode : index rv w x.toNat 9 = index rv w x.toNat 14 := short
    dsimp only
    rw [if_pos mode]
    exact Link.Reaches.tail _ _ _ _
  have regs (op : Alu) : Nested layout domain v pc u m (index op w x.toNat) a := by
    unfold index
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  exact r.store h next (regs rv) link input dst short inferred field x

/-- Both scalar encodings have the same three leading fields. The
  caller still owns any fourth byte and selects its width rule later. -/
def Inferred (text : List Nat) (domain : Nat → Prop) (s : Cpu) (site : Nat)
    (v : Registers) (pc : Nat) (u : Registers) (m a : RAM)
    (mode ptr : Nat) (f b : UInt8) :=
  ∃ cost w, Nested layout domain v pc u m w a ∧ w 8 = base v+24 ∧ w 9 = mode ∧
    w 10 = usual f b ∧ w 12 = rv.signed 8 f.toNat ∧ w 11 = ptr ∧
    Link.AtPC text domain s cost (site+60) w a

private theorem Reader.bits (r : Reader text start site take)
    (hit : Link.AtPC text domain s fuel (site+55) w a)
    (n : Nested layout domain v pc u m w a) (dst : w 8 = base v+24)
    (length : w 13 = b.toNat) (field : w 12 = rv.signed 8 f.toNat) (data : w 11 = ptr)
    (bits : ¬ 128 ≤ f.toNat) :
    Inferred text domain s site v pc u m a (w 9) ptr f b := by
  have test := r.code.empty w
  rw [length] at test
  by_cases zero : b.toNat = 0
  · rw [if_pos zero] at test
    have tiny := hit.then_tail r.leaf.toImage (by decide) test
    have one := tiny.then_tail r.leaf.toImage (by decide) (r.code.unit rv w)
    have value : rv.plus 0 1 = usual f b := by
      rw [usual, ReleaseSliceFields.inferred, if_neg bits, zero]; rfl
    exact ⟨_, _, n.write 10 _ (by decide), dst, rfl, value, field, data, one⟩
  rw [if_neg zero] at test
  have round := hit.then_tail r.leaf.toImage (by decide) test
  have next := round.then_tail r.leaf.toImage (by decide) (r.code.roundUp rv w)
  have value : rv.right (rv.plus (w 13) 7) 3 = usual f b := by rw [length, bit_width f b bits zero]
  exact ⟨_, _, (n.write 10 _ (by decide)).write 10 _ (by decide), dst, rfl, value, field, data, next⟩

theorem Reader.inferWidth {size : Nat} (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+50) w a)
    (n : Nested layout domain v pc u m w a) (dst : w 8 = base v+24)
    (borrow : Borrowed domain (layout.bottom v+8) ptr size a (f::x::b::bs)) (enough : 3 ≤ size) :
    Inferred text domain s site v pc u m a (w 9) ptr f b := by
  let t := raw rv w ptr f.toNat b.toNat
  have live : Nested layout domain v pc u m t a := by
    unfold t raw
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have test : Link.AtPC text domain s (fuel+5)
      (if 128 ≤ f.toNat then site+60 else site+55) t a := by
    have := h.top
    have := h.fits 2
    have := layout.top h
    have : layout.size = 48 := rfl
    have := borrow.fits
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.load, n.sp,
      show rv.plus (layout.bottom v) 8 = layout.bottom v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load borrow.slot borrow.pointer ?_
    rw [show rv.plus ptr 0 = ptr+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus ptr 2 = ptr+2 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 0 (by omega) f rfl) ?_
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 2 (by omega) b rfl) ?_
    have sign : rv.signedKey (t 12) < rv.signedKey 0 ↔ 128 ≤ f.toNat := (tag_bits f).2
    dsimp only
    by_cases bytes : 128 ≤ f.toNat
    · rw [if_pos (sign.mpr bytes), if_pos bytes]; exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt sign.mp bytes), if_neg bytes]; exact Link.Reaches.tail _ _ _ _
  by_cases bytes : 128 ≤ f.toNat
  · rw [if_pos bytes] at test
    exact ⟨_, _, live, dst, rfl, byte_width f b bytes, rfl, rfl, test⟩
  rw [if_neg bytes] at test
  exact r.bits (w := t) test live dst rfl rfl rfl bytes

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
