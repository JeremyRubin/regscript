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
  abi : SourceOp.Args w (start+638) sel
  machine : w 10 = v 10
  out : w 12 = base v+24
  savedSelector : w 8 = sel.toNat

theorem TruthCode.sourceCall (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+632) w a)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (fields : Target v w n mid stop) (machine : w 18 = v 10) (room : v 10+352 ≤ 2^64)
    (cond : readLE a 1 (base v+55) = sel.toNat) :
    ∃ t, Frame domain v pc t a ∧ SourceCall v t start sel ∧ Target v t n mid stop ∧
      Link.AtPC text domain s (fuel+6) source t a := by
  let entry := fun (op : Alu) =>
    put (sourceRegs op w sel.toNat) 1 (address (start+638))
  have facts (op : Alu) :
      let t := entry op
      Frame domain v pc t a ∧ t 1 = address (start+638) ∧ t 10 = op.plus (w 18) 0 ∧
      t 11 = op.plus sel.toNat 0 ∧ t 12 = op.plus (w 2) 24 ∧ t 8 = sel.toNat ∧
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
  rw [fields.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)] at out
  refine ⟨entry rv, held, ⟨⟨link, code.room, selector.trans (Nat.mod_eq_of_lt (by omega)), by rw [arg]; exact room,
    by rw [out]; omega⟩, arg, out, saved⟩,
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
