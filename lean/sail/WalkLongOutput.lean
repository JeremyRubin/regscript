import WalkLongModel

/-! The program slice stores its flags before decoding the offset.
  All six stores must stay below the walker's saved registers. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b d k : UInt8}
variable {indexed : Bool}

def flagsRAM (v w : Registers) (a : RAM) :=
  storeLE (storeLE a 1 (base v+38) (rv.byte (w 12))) 1 (base v+39) (rv.byte (w 11))

def bodyRAM (v w : Registers) (a : RAM) :=
  let z := storeLE a 4 (base v+24) (rv.low (w 12))
  let z := storeLE z 4 (base v+28) (rv.low (w 10))
  let z := storeLE z 4 (base v+32) (rv.low (w 10))
  storeLE z 2 (base v+36) (rv.half (w 11))

theorem retain {offset size : Nat} (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (small : offset+size ≤ 40) (value : Nat) :
    OperandReader (v 12) p len (storeLE a size (base v+offset) value) bs := by
  have := h.top
  have := h.room
  have := h.reader
  have := h.bytes
  exact input.keep fun i region => store_outside _ _ _ _ _ (by omega)

private theorem Long.output (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+37) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+292))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (status : rv.mask (rv.join (w 13) (w 14)) 1 = if programValid f x b d then 1 else 0) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame (.program indexed) [k] (f::x::b::d::bs)) := by
  have addr (i : Nat) (small : i < 16) : rv.plus (w 8) i = base v+24 + i := by
    rw [dst]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have next : Link.AtPC text domain s (fuel+6) (site+105) (put w 11 (rv.join (w 13) (w 14)))
      (bodyRAM v w a) := by
    apply hit.then_segment r.reader.leaf.toImage (by decide)
    rw [r.program.store, addr 0 (by decide), addr 4 (by decide), addr 8 (by decide),
      addr 12 (by decide)]
    iterate 4 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m w (bodyRAM v w a) := by
    unfold bodyRAM
    iterate 4 refine Nested.store ?_ h (layout.outer h (by decide)) _
    exact n
  have rest : OperandReader (v 12) p len (bodyRAM v w a) bs := by
    unfold bodyRAM
    iterate 4 refine retain h ?_ (by decide) _
    exact input
  apply r.reader.finish h next (live.write 11 _ (by decide)) link r.entry.back
  rw [program_frame, show put w 11 (rv.join (w 13) (w 14)) 11 = rv.join (w 13) (w 14) from rfl,
    status]
  split
  · exact ⟨rfl, rest⟩
  exact rfl

theorem Long.decodeProgram (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+22) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+292))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (first : w 13 = f.toNat) (second : w 14 = x.toNat) (third : w 15 = b.toNat) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame (.program indexed) [k] (f::x::b::d::bs)) := by
  have step : Link.AtPC text domain s (fuel+2) (site+24) w (flagsRAM v w a) := by
    have := h.top
    have := h.fits 2
    apply hit.then_segment r.reader.leaf.toImage (by decide)
    rw [r.program.flags, dst,
      show rv.plus (base v+24) 14 = base v+38 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+24) 15 = base v+39 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  have live (op : Alu) : Nested layout domain v pc u m (decode op w) (flagsRAM v w a) := by
    unfold decode
    iterate 13 refine Nested.write ?_ _ _ (by decide)
    unfold flagsRAM
    iterate 2 refine Nested.store ?_ h (layout.outer h (by decide)) _
    exact n
  have rest : OperandReader (v 12) p len (flagsRAM v w a) bs := by
    unfold flagsRAM
    iterate 2 refine retain h ?_ (by decide) _
    exact input
  have next := step.then_tail r.reader.leaf.toImage (by decide) (r.program.decode rv w)
  apply r.output h next (live rv) link rest dst
  have val (op : Alu) :
      op.mask (op.join (decode op w 13) (decode op w 14)) 1 =
        programStatus op (w 13) (w 14) (w 15) := rfl
  rw [val, first, second, third, program_status]

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
