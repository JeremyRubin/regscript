import WalkHashCount

/-! Recover the inline count from the top three bits. Check that
  writing the width and count preserves the unread range and both frames. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Hash

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

def fields (v : Registers) (b : UInt8) (a : RAM) :=
  let width := rv.byte (rv.plus (rv.mask b.toNat 31) 1)
  storeLE (storeLE a 1 (base v+56) width) 1 (base v+40) (rv.byte (rv.right b.toNat 5))

theorem at_fifteen (n : Nested layout domain v pc u m w a) (h : Caller domain v pc p len) :
    rv.plus (w 2) 15 = layout.bottom v+15 := by
  rw [n.sp]
  exact Nat.mod_eq_of_lt (by
    have := layout.top h
    have := h.top
    have := h.fits 2
    have : layout.size = 48 := rfl
    omega)

theorem unpack_count (b : UInt8) (w : Registers) :
    unpack rv w b.toNat 10 = b.toNat / 32 := Nat.shiftRight_eq_div_pow _ 5

theorem stored_count (v : Registers) (b : UInt8) (a : RAM) :
    readLE (fields v b a) 1 (base v+40) = b.toNat / 32 := by
  have small : b.toNat / 32 < 256 := by have := b.toNat_lt; omega
  unfold fields
  rw [show rv.right b.toNat 5 = b.toNat / 32 from Nat.shiftRight_eq_div_pow _ 5,
    show rv.byte (b.toNat / 32) = b.toNat / 32 from Nat.mod_eq_of_lt small]
  exact read_store _ _ _ _ small

theorem fields_live (n : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (b : UInt8) :
    Nested layout domain v pc u m (unpack rv w b.toNat) (fields v b a) ∧
      OperandReader (v 12) p len (fields v b a) bs := by
  constructor
  · unfold fields
    refine Nested.store ?_ h (layout.outer h (by decide)) _
    refine Nested.store ?_ h (layout.outer h (by decide)) _
    unfold unpack
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have := h.top
  have := h.room
  have := h.reader
  have := h.bytes
  refine input.keep ?_
  intro i range
  rw [fields, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem Reader.split (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+12) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (rd : u 8 = v 12) (dst : w 8 = base v+40) (reader : w 9 = v 12)
    (width : w 18 = base v+56) (input : OperandReader (v 12) p len a bs)
    (field : readLE a 1 (layout.bottom v+15) = b.toNat) :
    OperandStep text domain s v pc p len m (selectors (b::bs)) := by
  have step : Link.AtPC text domain s (fuel+7)
      (if 32 ≤ b.toNat then site+19 else site+21) (unpack rv w b.toNat) (fields v b a) := by
    have := h.top
    have := h.room
    have := h.fits 2
    have := layout.top h
    have := layout.below h
    have : layout.size = 48 := rfl
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.unpack, at_fifteen n h, width, dst,
      show rv.plus (base v+56) 0 = base v+56 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+40) 0 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field ?_
    refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
    by_cases short : 32 ≤ b.toNat
    · rw [if_neg (by rw [unpack_count]; omega), if_pos short]; exact Link.Reaches.tail _ _ _ _
    rw [if_pos (by rw [unpack_count]; omega), if_neg short]; exact Link.Reaches.tail _ _ _ _
  obtain ⟨live, data⟩ := fields_live n h input b
  rw [selectors_cons]
  split
  · rename_i short
    rw [if_pos short] at step
    have done := step.then_tail r.leaf.toImage (by decide) (r.code.inline_ rv _)
    exact r.accept h done (live.write 10 _ (by decide)) link rd rfl data (stored_count v b a)
  rename_i long
  rw [if_neg long] at step
  exact r.extra h step live link rd dst reader data

end Hash

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
