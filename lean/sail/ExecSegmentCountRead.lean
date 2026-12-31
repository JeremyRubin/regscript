import ExecSegmentCount

/-! Only CHAIN consumes a separate count. Use the same input register
  convention for the two loops by changing the volatile a4 in the
  saved reference state. Neither the stack nor the caller observes it. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

theorem Frame.counted (frame : Frame .plain domain v w pc m) (count : UInt8) :
    Frame .plain domain (RV64.put v 14 count.toNat) w pc m := by
  have stack := frame.stack
  refine ⟨⟨?_, stack.link, stack.room, stack.mapped⟩, frame.sp, ?_, ?_⟩
  · intro i
    have := count.toNat_lt
    unfold RV64.put
    split
    · omega
    exact stack.fits i
  · intro i fixed sp outside
    have ne : i ≠ 14 := by rintro rfl; contradiction
    exact (frame.fixed i fixed sp outside).trans (if_neg ne).symm
  intro x present
  have ne : x.1 ≠ 14 := (show ∀ r ∈ Form.plain.slots, r.1 ≠ 14 by decide) x present
  exact (frame.stored x present).trans (if_neg ne).symm

theorem CountCode.read (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+7) (put v 2 (Form.plain.base v)) m)
    (frame : Frame .plain domain v (put v 2 (Form.plain.base v)) pc m)
    (above : v 2 ≤ v 11) (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (b::bs)) :
    let a := OperandReader.advance (v 11) len (b::bs) 1 m
    ∃ t, Counted domain (RV64.put v 14 b.toNat) t pc a ∧
      Link.AtPC text domain s (fuel+5+6) (start+18) t a := by
  intro a
  let pos := len-(b::bs).length
  let w := put v 2 (Form.plain.base v)
  let r := loadedCount rv w len pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+5) (start+12) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, show put v 2 (Form.plain.base v) 11 = v 11 from rfl,
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  let t := readCount rv r p b.toNat
  have saved : Frame .plain domain v t pc m := by
    unfold t readCount r loadedCount
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have reader : r 19 = v 11 := Nat.mod_eq_of_lt (frame.stack.fits 11)
  refine ⟨t, ⟨(saved.keep (.refl _) (a := a) (fun _ _ hi =>
    store_outside _ _ _ _ _ (by omega))).counted b, Nat.mod_eq_of_lt (frame.stack.fits 10),
    rfl, Nat.mod_eq_of_lt (frame.stack.fits 12), reader, rfl⟩, ?_⟩
  apply next.then_segment image (by decide)
  rw [code.load, reader, show r 11 = pos from rfl,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) input.data ?_
  refine Link.Reaches.store rfl ?_
  rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) ?_
    (Link.Reaches.tail _ _ _ _)
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans input.head

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
