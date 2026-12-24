import WalkEqualLength

/-! Connect the signed tag load to the wire cases. The inline
  length store happens even when an extended length will replace it. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Equality

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

def tagged (tag : UInt8) (bs : List UInt8) :=
  if tag.toNat < 128 then some (.op [tag] bs)
  else if tag = 255 then longLiteral bs else literal [tag] (tag.toNat-128) bs

theorem tag_bits (tag : UInt8) :
    (rv.signedKey (rv.signed 8 tag.toNat) < rv.signedKey 0 ↔ ¬ tag.toNat < 128) ∧
    rv.mask (rv.signed 8 tag.toNat) 255 = tag.toNat ∧
    (¬ tag.toNat < 128 → rv.mask tag.toNat 127 = tag.toNat-128) :=
  (show ∀ i : Fin 256,
    (rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ ¬ i.val < 128) ∧
    rv.mask (rv.signed 8 i.val) 255 = i.val ∧
    (¬ i.val < 128 → rv.mask i.val 127 = i.val-128) by decide +kernel) tag.toFin

private theorem Reader.inlineOrLong (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+13) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+495))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12)
    (field : w 10 = rv.signed 8 tag.toNat) (literal_ : ¬ tag.toNat < 128) :
    OperandStep text domain s v pc p len m (tagged tag bs) := by
  let t := length rv w
  let dst := layout.bottom v+7
  let value := rv.byte (t 11)
  have regs : Nested layout domain v pc u m t a := by
    unfold t length
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have area : layout.local v dst 1 := layout.inner h (by decide) (by decide)
  have live := regs.store h area value
  have data : OperandReader (v 12) p len (storeLE a 1 dst value) bs := by
    have := h.reader
    have := h.bytes
    have := layout.below h
    have := layout.top h
    have := h.top
    have : layout.size = 32 := rfl
    exact input.keep fun i region => store_outside _ _ _ _ _ (by unfold dst; omega)
  have raw : t 10 = tag.toNat := by
    change rv.mask (w 10) 255 = tag.toNat
    rw [field, (tag_bits tag).2.1]
  have width : t 11 = tag.toNat-128 := by
    change rv.mask (t 10) 127 = tag.toNat-128
    rw [raw]; exact (tag_bits tag).2.2 literal_
  have esc : t 12 = (255 : UInt8).toNat := rfl
  have step : Link.AtPC text domain s (fuel+5)
      (if tag = 255 then site+18 else site+28) t (storeLE a 1 dst value) := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.length, at_seven n h]
    refine Link.Reaches.store rfl ?_
    change Link.Reaches domain
      (if t 10 ≠ t 12 then .tail (address (site+28)) t else .tail (address (site+18)) t) _ _
    rw [raw, esc]
    by_cases eq : tag = 255
    · rw [if_neg (fun ne => ne (congrArg UInt8.toNat eq)), if_pos eq]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (fun h => eq (UInt8.toNat_inj.mp h)), if_neg eq]
    exact Link.Reaches.tail _ _ _ _
  rw [tagged, if_neg literal_]
  split
  · rename_i eq
    rw [if_pos eq] at step
    exact r.long h step live link data rd
  rename_i other
  rw [if_neg other] at step
  exact r.span h step live link data rd width

theorem Reader.classify (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+9) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+495))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12)
    (out : w 9 = base v+24) (field : readLE a 1 (base v+24) = tag.toNat) :
    OperandStep text domain s v pc p len m (tagged tag bs) := by
  have := h.top
  have := h.room
  have := h.fits 2
  let t := put w 10 (rv.signed 8 tag.toNat)
  have next : Nested layout domain v pc u m t a := n.write 10 _ (by decide)
  have step : Link.AtPC text domain s (fuel+2)
      (if tag.toNat < 128 then site+11 else site+13) t a := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.sign, out, show rv.plus (base v+24) 0 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field ?_
    dsimp only
    simp only [(tag_bits tag).1, ite_not]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases scalar : tag.toNat < 128
  · rw [if_pos scalar] at step
    have back := step.then_tail r.leaf.toImage (by decide) (r.code.scalar rv t)
    rw [tagged, if_pos scalar]
    exact r.finish h back (next.write 10 _ (by decide)) link ⟨rfl, input⟩
  rw [if_neg scalar] at step
  exact r.inlineOrLong h step next link input rd rfl scalar

end Equality

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
