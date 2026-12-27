import WalkTruthArm

/-! Save the two branch limits and slot below the source output span. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}

structure SourceCall (v w : Registers) (start : Nat) (sel : UInt8) : Prop where
  abi : SourceOp.Args w (start+488) sel
  machine : w 10 = v 10
  out : w 12 = base v+56
  savedSelector : w 9 = sel.toNat

theorem TruthCode.saveTarget (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+479) w m)
    (live : Frame domain v pc w m) (h : Caller domain v pc p len) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (range : mid ≤ stop) (within : stop ≤ len)
    (rd : w 8 = v 12) (slot : w 15 = v 12+12*n) (splitPC : w 11 = mid) (resume : w 13 = stop)
    (cond : readLE m 1 (base v+55) = sel.toNat) (cursor : readLE m 8 (v 12+16) = pos) :
    ∃ a, Frame domain v pc w a ∧ Outside v a m ∧ Target v w a n mid stop ∧
      readLE a 1 (base v+55) = sel.toNat ∧ readLE a 8 (v 12+16) = pos ∧
      Link.AtPC text domain s (fuel+3) (start+482) w a := by
  let a := storeLE (storeLE (storeLE m 8 (base v+8) (v 12+12*n)) 8 (base v+24) stop)
    8 (base v+16) mid
  have := h.top
  have := h.room
  have := h.fits 2
  have := stack.room
  have := stack.apart
  have keep (i : Nat) (other : i < base v+8 ∨ base v+32 ≤ i) : a i = m i := by
    unfold a
    iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  have sp := live.sp
  refine ⟨a, live.keep (.refl _) (fun i lo hi => keep i (by omega)),
    fun i lo _ => keep i (by omega), ⟨rd, sp, ?_, read_store _ _ _ _ (by omega), ?_⟩,
    (read_same _ _ (fun i lo hi => keep i (by omega))).trans cond,
    (read_same _ _ (fun i lo hi => keep i (by omega))).trans cursor, ?_⟩
  · unfold a
    iterate 2 rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold a
    rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  apply hit.then_segment image (by decide)
  rw [code.save, slot, splitPC, resume, sp,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  iterate 3 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem TruthCode.sourceCall (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+482) w a)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (fields : Target v w a n mid stop) (machine : w 9 = v 10) (room : v 10+352 ≤ 2^64)
    (cond : readLE a 1 (base v+55) = sel.toNat) :
    ∃ t, Frame domain v pc t a ∧ SourceCall v t start sel ∧ Target v t a n mid stop ∧
      Link.AtPC text domain s (fuel+6) source t a := by
  let entry := fun (op : Alu) =>
    put (sourceRegs op w sel.toNat) 1 (address (start+488))
  have facts (op : Alu) :
      let t := entry op
      Frame domain v pc t a ∧ t 1 = address (start+488) ∧ t 10 = op.plus (w 9) 0 ∧
      t 11 = sel.toNat ∧ t 12 = op.plus (w 2) 56 ∧ t 9 = op.plus sel.toNat 0 ∧
      t 8 = w 8 ∧ t 2 = w 2 := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold entry sourceRegs
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact live
  obtain ⟨held, link, arg, selector, out, saved, rd, sp⟩ := facts rv
  have := h.top
  have := h.room
  have := h.fits 2
  have := sel.toNat_lt
  rw [machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (by omega)] at arg
  rw [fields.sp, show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega)] at out
  refine ⟨entry rv, held, ⟨⟨link, code.room, selector, by rw [arg]; exact room,
    by rw [out]; omega⟩, arg, out, saved.trans (Nat.mod_eq_of_lt (by omega))⟩,
    ⟨rd.trans fields.reader, sp.trans fields.sp, fields.slot, fields.splitPC, fields.resume⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.setup, fields.sp,
    show rv.plus (base v) 55 = base v+55 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) cond ?_
  rw [Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
