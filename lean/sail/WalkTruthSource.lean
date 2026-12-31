import WalkTruthArm

/-! Save the slot and resume position below the source output span.
The split position stays in callee-saved register s3. -/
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
  abi : SourceOp.Args w (start+493) sel
  machine : w 10 = v 10
  out : w 12 = base v+40
  savedSelector : w 8 = sel.toNat

theorem TruthCode.saveTarget (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+485) w m)
    (live : Frame domain v pc w m) (h : Caller domain v pc p len) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (rd : w 9 = v 12) (slot : w 14 = v 12+12*n) (splitPC : w 19 = mid) (resume : w 12 = stop)
    (cond : readLE m 1 (base v+39) = sel.toNat) (cursor : readLE m 8 (v 12+16) = pos) :
    ∃ a, Frame domain v pc w a ∧ Outside v a m ∧ Target v w a n mid stop ∧
      readLE a 1 (base v+39) = sel.toNat ∧ readLE a 8 (v 12+16) = pos ∧
      Link.AtPC text domain s (fuel+2) (start+487) w a := by
  let a := storeLE (storeLE m 8 (base v) (v 12+12*n)) 8 (base v+8) stop
  have := h.top
  have := h.room
  have := h.fits 2
  have := stack.room
  have := stack.apart
  have keep (i : Nat) (other : i < base v ∨ base v+16 ≤ i) : a i = m i := by
    unfold a
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  have sp := live.sp
  refine ⟨a, live.keep (.refl _) (fun i lo hi => keep i (by omega)),
    fun i lo _ => keep i (by omega), ⟨rd, sp, ?_, splitPC, read_store _ _ _ _ (by omega)⟩,
    (read_same _ _ (fun i lo hi => keep i (by omega))).trans cond,
    (read_same _ _ (fun i lo hi => keep i (by omega))).trans cursor, ?_⟩
  · unfold a
    rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  apply hit.then_segment image (by decide)
  rw [code.save, slot, resume, sp,
    show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
  iterate 2 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem TruthCode.sourceCall (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+487) w a)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (fields : Target v w a n mid stop) (machine : w 18 = v 10) (room : v 10+352 ≤ 2^64)
    (cond : readLE a 1 (base v+39) = sel.toNat) :
    ∃ t, Frame domain v pc t a ∧ SourceCall v t start sel ∧ Target v t a n mid stop ∧
      Link.AtPC text domain s (fuel+6) source t a := by
  let entry := fun (op : Alu) =>
    put (sourceRegs op w sel.toNat) 1 (address (start+493))
  have facts (op : Alu) :
      let t := entry op
      Frame domain v pc t a ∧ t 1 = address (start+493) ∧ t 10 = op.plus (w 18) 0 ∧
      t 11 = op.plus sel.toNat 0 ∧ t 12 = op.plus (w 2) 40 ∧ t 8 = sel.toNat ∧
      t 9 = w 9 ∧ t 2 = w 2 := by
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
  rw [fields.sp, show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)] at out
  refine ⟨entry rv, held, ⟨⟨link, code.room, selector.trans (Nat.mod_eq_of_lt (by omega)), by rw [arg]; exact room,
    by rw [out]; omega⟩, arg, out, saved⟩,
    ⟨rd.trans fields.reader, sp.trans fields.sp, fields.slot, fields.splitPC, fields.resume⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.setup, fields.sp,
    show rv.plus (base v) 39 = base v+39 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) cond ?_
  rw [Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
