import WalkSliceCode
import WalkSliceModel

/-! Follow the width code, the final store into RsSlice and the
  minimality comparison through both return sequences. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b : UInt8}

theorem Reader.finish {ret : Nat} {result : Option Wire.Frame} (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+147) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address ret)
    (jump : ∀ t, runSegment (loadLinked text 0) rv 1 ret t = .tail (address (start+154)) t)
    (out : ScanResult v p len a (rv.mask (w 11) 1) result) :
    OperandStep text domain s v pc p len m result := by
  have last := hit.then_tail r.leaf.toImage (by decide) (r.code.status rv w)
  obtain ⟨_, t, _, frame, eq, back⟩ := (n.write 10 _ (by decide)).finish h r.leaf.toImage
    r.code.pop last link
  have ret := r.exit_.packed (back.then_tail r.leaf.toImage (by decide) (jump t)) frame
  change t 10 = rv.mask (w 11) 1 at eq
  rw [eq] at ret
  exact out.step n.same (fun _ => ret)

theorem compare_value (op : Alu) (w : Registers) :
    Slice.compare op w 11 =
      op.join (w 11) (op.ltU 0 (op.xor (op.addWord (w 12) 0) (op.addWord (w 10) 0))) := rfl

theorem Reader.compare (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+133) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (inferred : w 10 = usual f b) (implicit_ : w 11 = rv.ltU (tag f) 1)
    (chosen : w 12 = width (tag f) (usual f b)) (x : UInt8) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] (f::x::b::bs)) := by
  let z := storeLE a 4 (base v+32) (rv.low (w 12))
  have := h.top
  have := h.fits 2
  have next : Link.AtPC text domain s (fuel+7) (site+147) (Slice.compare rv w) z := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.compare, dst,
      show rv.plus (base v+24) 8 = base v+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have live (op : Alu) : Nested layout domain v pc u m (Slice.compare op w) z := by
    unfold Slice.compare
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n.store h (layout.outer h (by decide)) _
  have value : rv.mask (Slice.compare rv w 11) 1 =
      if valid (tag f) (usual f b) then 1 else 0 := by
    rw [compare_value, inferred, implicit_, chosen]
    exact checkWidth_eq (tag_small f) (usual_small f b)
  apply r.finish h next (live rv) link r.code.back
  rw [value, frame_cons]
  split
  · refine ⟨rfl, input.keep ?_⟩
    have := h.reader
    have := h.bytes
    have := h.room
    exact fun i range => store_outside _ _ _ _ _ (by omega)
  rfl

theorem Reader.pick (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+126) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (inferred : w 10 = usual f b) (raw : w 12 = rv.signed 8 f.toNat) (x : UInt8) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] (f::x::b::bs)) := by
  have regs (op : Alu) : Nested layout domain v pc u m (Slice.pick op w) a := by
    unfold Slice.pick
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have k : Slice.pick rv w 13 = tag f := by
    change rv.right (rv.left (w 12) 58) 62 = tag f
    rw [raw, (tag_bits f).1]
  have mode : Slice.pick rv w 11 = rv.ltU (tag f) 1 := congrArg (fun z => rv.ltU z 1) k
  have test := r.code.pick rv w
  dsimp only at test
  rw [k] at test
  by_cases zero : tag f = 0
  · rw [if_pos zero] at test
    refine r.compare h (hit.then_tail r.leaf.toImage (by decide) test) (regs rv)
      link input dst inferred mode ?_ x
    change rv.plus (w 10) 0 = _
    rw [inferred, width, if_pos zero]
    exact Nat.mod_eq_of_lt (by have := usual_small f b; omega)
  rw [if_neg zero] at test
  have choose := hit.then_tail r.leaf.toImage (by decide) test
  have pow := choose.then_tail r.leaf.toImage (by decide) (r.code.power rv _)
  have live : Nested layout domain v pc u m (power rv (Slice.pick rv w)) a := by
    unfold power
    iterate 2 refine Nested.write ?_ _ _ (by decide)
    exact regs rv
  refine r.compare h pow live link input dst inferred mode ?_ x
  change rv.leftWord (rv.plus 0 1) (Slice.pick rv w 13) = _
  rw [k, power_eq (tag_small f), width, if_neg zero]

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
