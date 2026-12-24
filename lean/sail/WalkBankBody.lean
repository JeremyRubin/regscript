import WalkBankAge

/-! The 0x40 group, 0xa0 and 0xa6 take an age. IDs below 0xa0 use
  the low nibble, while explicit IDs replace the byte in the same slot. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

theorem Reader.bodyScan (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+17) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id)
    (kind : w 18 = k.toNat) :
    Step text domain s v pc p len m wire (body banks k id bs) := by
  let t := pair rv w (rv.mask (w 18) 240) 64
  have live : Nested layout domain v pc u m t a :=
    (n.write 10 _ (by decide)).write 11 _ (by decide)
  have group := r.code.group rv w
  dsimp only at group
  have eq : t 10 = t 11 ↔ k.toNat / 16 = 4 := by
    change rv.mask (w 18) 240 = rv.plus 0 64 ↔ _
    rw [kind]
    exact (show ∀ i : Fin 256, rv.mask i.val 240 = rv.plus 0 64 ↔ i.val / 16 = 4
      by decide +kernel) k.toFin
  unfold body
  by_cases baseGroup : k.toNat / 16 = 4
  · rw [if_pos (eq.mpr baseGroup)] at group
    rw [if_pos (.inl baseGroup)]
    exact r.ageScan h (hit.then_tail r.exit_.image (by decide) group) live link fields input
      rd machine want
  rw [if_neg (mt eq.mp baseGroup)] at group
  have next := hit.then_tail r.exit_.image (by decide) group
  let j := pair rv t (rv.mask (t 18) 255) 166
  have now : Nested layout domain v pc u m j a :=
    (live.write 10 _ (by decide)).write 11 _ (by decide)
  have value : j 10 = k.toNat := by
    change rv.mask (w 18) 255 = _
    rw [kind]
    exact (show ∀ i : Fin 256, rv.mask i.val 255 = i.val by decide +kernel) k.toFin
  have last := r.code.last rv t
  dsimp only at last
  have lastEq : j 10 = j 11 ↔ k = 166 := by rw [value, ← UInt8.toNat_inj]; rfl
  by_cases lastTag : k = 166
  · rw [if_pos (lastEq.mpr lastTag)] at last
    rw [if_pos (.inr (.inr lastTag))]
    exact r.ageScan h (next.then_tail r.exit_.image (by decide) last) now link fields input
      rd machine want
  rw [if_neg (mt lastEq.mp lastTag)] at last
  have step := next.then_tail r.exit_.image (by decide) last
  have first := r.code.first rv j
  dsimp only at first
  have firstEq : j 10 = put j 11 (rv.plus 0 160) 11 ↔ k = 160 := by
    rw [value, ← UInt8.toNat_inj]; rfl
  have written := now.write 11 (rv.plus 0 160) (by decide)
  by_cases firstTag : k = 160
  · rw [if_neg (fun ne => ne (firstEq.mpr firstTag))] at first
    rw [if_pos (.inr (.inl firstTag))]
    exact r.ageScan h (step.then_tail r.exit_.image (by decide) first) written link fields input
      rd machine want
  rw [if_pos (mt firstEq.mp firstTag)] at first
  rw [if_neg (by simp [baseGroup, firstTag, lastTag])]
  exact r.ok h (step.then_tail r.exit_.image (by decide) first) written link input

theorem Reader.explicit (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+12) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (kind : w 18 = k.toNat) :
    Step text domain s v pc p len m wire
      (match (generalizing := false) bs with | [] => none | x::rest => body banks k x.toNat rest) := by
  have read := r.test (wire := wire) h link r.code.bank
    (r.byteRead h hit n input rd (by decide) r.code.bank)
  cases bs with
  | nil => exact read
  | cons x rest =>
    obtain ⟨t, z, _, saved, live, _, next, data, value⟩ := read
    exact r.bodyScan h next live link fields data ((saved 8 (by decide) rfl).trans rd)
      ((saved 9 (by decide) rfl).trans machine) value ((saved 18 (by decide) rfl).trans kind)

theorem Reader.initialScan (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+5) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 11 = v 12) (machine : w 10 = v 10) (kind : w 12 = k.toNat)
    (valid : b.toNat % 16 ≠ 15) :
    Step text domain s v pc p len m wire (parse banks b k bs) := by
  let t := initial rv w
  let z := storeLE a 1 (layout.bottom v+15) (k.toNat % 16)
  have live : Nested layout domain v pc u m t z := by
    refine Nested.store ?_ h (layout.inner h (by decide) (by decide)) _
    unfold t initial
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  obtain ⟨_, _, _⟩ := scratch h
  have := h.reader
  have := h.bytes
  have := k.toNat_lt
  have data : OperandReader (v 12) p len z bs :=
    input.keep fun i region => store_outside _ _ _ _ _ (by omega)
  have want : readLE z 1 (layout.bottom v+15) = k.toNat % 16 := read_store _ _ _ _ (by omega)
  have reader : t 8 = v 12 := by
    change rv.plus (w 11) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have mReg : t 9 = v 10 := by
    change rv.plus (w 10) 0 = _
    rw [machine]; exact Nat.mod_eq_of_lt (h.fits 10)
  have tag : t 18 = k.toNat := by
    change rv.plus (w 12) 0 = _
    rw [kind]; exact Nat.mod_eq_of_lt (by omega)
  have low : rv.byte (t 10) = k.toNat % 16 := by
    change rv.byte (rv.mask (w 12) 15) = _
    rw [kind]
    exact (show ∀ i : Fin 256, rv.byte (rv.mask i.val 15) = i.val % 16 by decide +kernel) k.toFin
  have step : Link.AtPC text domain s (fuel+7)
      (if k.toNat < 160 then site+17 else site+12) t z := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.code.init, n.sp,
      show rv.plus (layout.bottom v) 15 = layout.bottom v+15 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store low ?_
    change Link.Reaches domain
      (if w 12 < 160 then .tail (address (site+17)) t else .tail (address (site+12)) t) z _
    rw [kind]
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold parse
  rw [if_neg valid]
  by_cases short : k.toNat < 160
  · rw [if_pos short] at step ⊢
    exact r.bodyScan h step live link fields data reader mReg want tag
  rw [if_neg short] at step ⊢
  exact r.explicit h step live link fields data reader mReg tag

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
