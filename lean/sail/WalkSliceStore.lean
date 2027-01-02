import WalkSliceWidth

/-! The scalar and short paths write all 16 bytes of the caller's
  RsSlice before replacing the width. Preflight only observes the status. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b : UInt8}

def output (v w : Registers) (a : RAM) :=
  let z := storeLE a 4 (base v+24) (rv.low (w 17))
  let z := storeLE z 4 (base v+28) (rv.low (w 13))
  let z := storeLE z 4 (base v+32) (rv.low 0)
  let z := storeLE z 1 (base v+36) (rv.byte (w 15))
  let z := storeLE z 1 (base v+37) (rv.byte (program rv w 13))
  let z := storeLE z 1 (base v+38) (rv.byte (w 6))
  storeLE z 1 (base v+39) (rv.byte (w 7))

theorem output_reader (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (w : Registers) : OperandReader (v 12) p len (output v w a) bs := by
  have := h.top
  have := h.reader
  have := h.bytes
  have := h.room
  refine input.keep ?_
  intro i region
  unfold output
  iterate 7 rw [store_outside _ _ _ _ _ (by omega)]

theorem output_live (n : Nested layout domain v pc u m w a) (h : Caller domain v pc p len) :
    Nested layout domain v pc u m (program rv w) (output v w a) := by
  have regs (op : Alu) : Nested layout domain v pc u m (program op w) a := by
    unfold program
    iterate 2 refine Nested.write ?_ _ _ (by decide)
    exact n
  unfold output
  iterate 7 refine Nested.store ?_ h (layout.outer h (by decide)) _
  exact regs rv

theorem Reader.save (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+116) w a)
    (dst : w 8 = base v+24) :
    Link.AtPC text domain s (fuel+10) (if w 9 ≠ w 14 then site+140 else site+126)
      (program rv w) (output v w a) := by
  have addr (k : Nat) (inside : k < 16) : rv.plus (w 8) k = base v+24+k := by
    rw [dst]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have mode (op : Alu) : program op w 9 = w 9 ∧ program op w 14 = w 14 := ⟨rfl, rfl⟩
  apply hit.then_segment r.leaf.toImage (by decide)
  rw [r.code.save, addr 0 (by decide), addr 4 (by decide), addr 8 (by decide),
    addr 12 (by decide), addr 13 (by decide), addr 14 (by decide), addr 15 (by decide)]
  iterate 7 refine Link.Reaches.store rfl ?_
  rw [(mode rv).1, (mode rv).2]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Reader.store (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+108) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (short : w 9 = w 14)
    (inferred : w 10 = usual f b) (raw : w 12 = rv.signed 8 f.toNat) (x : UInt8) :
    OperandStep text domain s v pc p len m (ReleaseSliceFields.frame .short [] (f::x::b::bs)) := by
  have regs (op : Alu) : Nested layout domain v pc u m (flags op w) a := by
    unfold flags
    iterate 8 refine Nested.write ?_ _ _ (by decide)
    exact n
  have next := hit.then_tail r.leaf.toImage (by decide) (r.code.flags rv w)
  have done := r.save h next dst
  have eq (op : Alu) : flags op w 9 = flags op w 14 := short
  rw [if_neg (fun ne => ne (eq rv))] at done
  exact r.pick h done (output_live (regs rv) h) link (output_reader h input _) dst inferred raw x

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
