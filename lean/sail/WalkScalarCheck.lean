import WalkLongBorrow

/-! Explicit scalar widths are minimal for selectors below 15 only
  when they differ from the inferred width and from 2, 4 and 8. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b d k : UInt8}

private theorem Long.scalarReturn (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+147) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs)
    (status : rv.mask (w 11) 1 = if scalarValid f b d then 1 else 0) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  apply r.reader.finish h hit n link r.entry.back
  rw [status, scalar_frame]
  split
  · exact ⟨rfl, input⟩
  exact rfl

private theorem Long.different (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+153) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (one : w 11 = 1) (width : w 12 = d.toNat)
    (short : ¬ 15 ≤ f.toNat % 64) (diff : d.toNat ≠ usual f b) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  have test := r.scalar.large rv w
  dsimp only at test
  rw [width, show rv.plus 0 8 = 8 by rfl] at test
  have live := n.write 10 8 (by decide)
  by_cases large : 8 < d.toNat
  · rw [if_pos large] at test
    apply r.scalarReturn h (hit.then_tail r.reader.leaf.toImage (by decide) test) live link input
    have ok : scalarValid f b d := .inr ⟨diff, by omega, by omega, by omega⟩
    rw [if_pos ok, show put w 10 8 11 = 1 from one]
    decide +kernel
  rw [if_neg large] at test
  have first := hit.then_tail r.reader.leaf.toImage (by decide) test
  have last := first.then_tail r.reader.leaf.toImage (by decide) (r.scalar.small rv _)
  apply r.scalarReturn h last ((live.write 10 _ (by decide)).write 11 _ (by decide)) link input
  change rv.mask (rv.right (rv.plus 0 235) (w 12 % 64)) 1 = _
  rw [width, scalar_mask _ (by omega)]
  simp [scalarValid, short, diff]

private theorem Long.sameWidth (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+145) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (one : w 11 = 1) (width : w 12 = d.toNat)
    (inferred : w 10 = usual f b) (short : ¬ 15 ≤ f.toNat % 64) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  have test := r.scalar.usual w
  rw [inferred, width] at test
  by_cases diff : d.toNat ≠ usual f b
  · rw [if_pos (Ne.symm diff)] at test
    exact r.different h (hit.then_tail r.reader.leaf.toImage (by decide) test) n link input
      one width short diff
  rw [if_neg (fun ne => diff (Ne.symm ne))] at test
  have first := hit.then_tail r.reader.leaf.toImage (by decide) test
  have last := first.then_tail r.reader.leaf.toImage (by decide) (r.reader.code.fail rv _)
  apply r.scalarReturn h last (n.write 11 _ (by decide)) link input
  have bad : ¬ scalarValid f b d := fun ok => diff (ok.resolve_left short).1
  rw [if_neg bad, put, if_pos rfl]
  decide +kernel

theorem Long.checkWidth (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+140) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (inferred : w 10 = usual f b) (data : w 11 = ptr) (selector : w 15 = f.toNat % 64)
    (fits : ptr+4 ≤ 2^64) (mapped : Mapped domain 1 (ptr+3)) (width : readLE a 1 (ptr+3) = d.toNat) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  let z := storeLE a 4 (base v+32) (rv.low d.toNat)
  have step : Link.AtPC text domain s (fuel+5)
      (if 15 ≤ f.toNat % 64 then site+147 else site+145) (explicit rv w d.toNat) z := by
    have := h.top
    have := h.fits 2
    apply hit.then_segment r.reader.leaf.toImage (by decide)
    rw [r.scalar.store, data, dst, selector,
      show rv.plus ptr 3 = ptr+3 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+24) 8 = base v+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped width ?_
    refine Link.Reaches.store rfl ?_
    rw [show rv.plus 0 14 = 14 by rfl]
    by_cases hi : 15 ≤ f.toNat % 64
    · rw [if_pos (show 14 < f.toNat % 64 from hi), if_pos hi]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (show ¬ 14 < f.toNat % 64 from hi), if_neg hi]
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m (explicit rv w d.toNat) z := by
    unfold explicit
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n.store h (layout.outer h (by decide)) _
  have rest : OperandReader (v 12) p len z bs := retain h input (by decide) _
  by_cases hi : 15 ≤ f.toNat % 64
  · rw [if_pos hi] at step
    apply r.scalarReturn h step live link rest
    rw [if_pos (show scalarValid f b d from Or.inl hi)]
    change rv.mask (rv.plus 0 1) 1 = 1
    decide +kernel
  rw [if_neg hi] at step
  exact r.sameWidth h step live link rest rfl rfl inferred hi

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
