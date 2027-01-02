import WalkScalarCheck

/-! The scalar helper rereads the explicit width after its initial
  output stores. The borrowed program bytes must still be intact. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b d k : UInt8}

private theorem savedWidth (h : Caller domain v pc p len) (w : Registers)
    (bounds : p ≤ ptr ∧ ptr+4 ≤ p+len) (width : readLE a 1 (ptr+3) = d.toNat) :
    readLE (output v w a) 1 (ptr+3) = d.toNat := by
  have := h.top
  have := h.bytes
  have := h.room
  refine (read_same _ _ ?_).trans width
  intro i lo hi
  unfold output
  iterate 7 rw [store_outside _ _ _ _ _ (by omega)]

private theorem Long.saveScalar (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+106) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (inferred : w 10 = usual f b) (data : w 11 = ptr) (raw : w 12 = rv.signed 8 f.toNat)
    (scalar : w 9 ≠ w 14) (bounds : p ≤ ptr ∧ ptr+4 ≤ p+len)
    (borrow : Borrowed domain (layout.bottom v+8) ptr 4 a (f::x::b::d::bs)) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  have first := hit.then_tail r.reader.leaf.toImage (by decide) (r.scalar.select rv w)
  have next := first.then_tail r.reader.leaf.toImage (by decide) (r.scalar.unpack rv _)
  let t (op : Alu) := unpack op (put w 15 (op.plus 0 63))
  have live (op : Alu) : Nested layout domain v pc u m (t op) a := by
    unfold t unpack
    iterate 8 refine Nested.write ?_ _ _ (by decide)
    exact n
  have done := r.reader.save h next dst
  have test (op : Alu) : t op 9 ≠ t op 14 := scalar
  rw [if_pos (test rv)] at done
  have selector : Slice.program rv (t rv) 15 = f.toNat % 64 := by
    have value (op : Alu) : Slice.program op (t op) 15 = op.mask (w 12) (op.plus 0 63) := rfl
    rw [value, raw, show rv.plus 0 63 = 63 by rfl, scalar_selector]
  have width := savedWidth (d := d) h (t rv) bounds (borrow.bytes 3 (by decide) d rfl)
  exact r.checkWidth h done (output_live (live rv) h) link (output_reader h input _) dst
    inferred data selector borrow.fits (fun i lo hi => borrow.mapped i (by omega) (by omega)) width

private theorem Long.indexScalar (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+102) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (mode : w 9 = 0)
    (inferred : w 10 = usual f b) (data : w 11 = ptr) (raw : w 12 = rv.signed 8 f.toNat)
    (bounds : p ≤ ptr ∧ ptr+4 ≤ p+len)
    (borrow : Borrowed domain (layout.bottom v+8) ptr 4 a (f::x::b::d::bs)) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs)) := by
  have scalar : Slice.index rv w x.toNat 9 ≠ Slice.index rv w x.toNat 14 := by
    change w 9 ≠ rv.plus 0 48
    rw [mode]; decide
  have next : Link.AtPC text domain s (fuel+4) (site+106) (Slice.index rv w x.toNat) a := by
    have := borrow.fits
    apply hit.then_segment r.reader.leaf.toImage (by decide)
    rw [r.reader.code.first, data, show rv.plus ptr 1 = ptr+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 1 (by decide) x rfl) ?_
    dsimp only
    rw [if_neg scalar]
    exact Link.Reaches.tail _ _ _ _
  have regs (op : Alu) : Nested layout domain v pc u m (Slice.index op w x.toNat) a := by
    unfold Slice.index
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  exact r.saveScalar h next (regs rv) link input dst inferred data raw scalar bounds borrow

theorem Long.scalarScan (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+43) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+396))
    (input : OperandReader (v 12) p len a bs) (nonnull : p ≠ 0)
    (dst : w 8 = base v+24) (mode : w 9 = 0) (rd : w 10 = v 12) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .scalar [0] bs) := by
  have test := r.reader.code.mode rv w
  dsimp only at test
  rw [mode, if_pos (by decide)] at test
  have first := hit.then_tail r.reader.leaf.toImage (by decide) test
  have second := first.then_tail r.reader.leaf.toImage (by decide) (r.reader.code.scalar rv _)
  let t := put (put w 11 (rv.plus 0 48)) 11 (rv.plus 0 4)
  have setup := r.reader.code.span rv t
  rw [Replay.direct_call r.reader.code.borrow] at setup
  have call := second.then_tail r.reader.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (spanArgs rv t) 1 (address (site+91))) a := by
    unfold spanArgs t
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have size : put (spanArgs rv t) 1 (address (site+91)) 11 = 4 := rfl
  have out := r.span h call args link input nonnull (back := site+91) (next := site+92) rfl
    dst rd size (slotAddress (w := w) h n) r.reader.code.test
  by_cases good : 4 ≤ bs.length
  · rw [if_pos good] at out
    have bounds : p ≤ p+(len-bs.length) ∧ p+(len-bs.length)+4 ≤ p+len := by
      have := input.remaining
      omega
    obtain ⟨_, t, _, live, write, reg, rest, borrow, ready⟩ := out
    have scalar : t 9 = 0 := reg.trans mode
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp at good
    | f::x::b::d::bs =>
      obtain ⟨_, _, active, target, saved, width, field, data, step⟩ :=
        r.reader.inferWidth h ready live write borrow (by decide)
      exact r.indexScalar h step active link rest target (saved.trans scalar) width data field
        bounds borrow
  rw [if_neg good] at out
  rw [ReleaseSliceFields.scan_eq, if_neg (show ¬ ReleaseSliceFields.size .scalar ≤ bs.length
    from good)]
  exact out

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
