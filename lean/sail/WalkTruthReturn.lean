import WalkTruthSource

/-! Read the returned source span without disturbing the saved branch limits. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {ptr : Nat}

def Evaluated (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (m : RAM) (start n pos mid stop : Nat) (answer : Option Bool) :=
  ∃ a w, Frame domain v pc w a ∧ Outside v a m ∧ readLE a 8 (v 12+16) = pos ∧
    Target v w a n mid stop ∧ Decision text domain s w a start answer

theorem TruthCode.returned (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (cursor : readLE a 8 (v 12+16) = pos) (fields : Target v w a n mid stop)
    (call : SourceCall v w start sel)
    (back : SourceOp.Back text domain s w (start+488) 1 (SourceOp.output w ptr bs.length a))
    (borrow : SourceOp.Borrow domain (SourceOp.output w ptr bs.length a) ptr bs) :
    Evaluated text domain s v pc a start n pos mid stop (ReleaseControl.branchTruth sel bs) := by
  let z := SourceOp.output w ptr bs.length a
  obtain ⟨_, t, saved, one, hit⟩ := back
  have step := code.success t
  rw [one, if_neg (by decide)] at step
  have := h.top
  have := h.fits 2
  have := h.room
  have := h.reader
  have keep (i : Nat) (away : i < base v+56 ∨ base v+72 ≤ i) : z i = a i :=
    SourceOp.output.keep (by rw [call.out]; omega)
  have frame : Frame domain v pc t z := by
    apply live.keep (fun i _ q => saved i q)
    have := live.sp
    exact fun i lo hi => keep i (by omega)
  have room := borrow.room
  obtain ⟨pt, size⟩ := SourceOp.output.fields (v := w) (m := a)
    (p := ptr) (len := bs.length) (by omega) (by omega)
  rw [call.out] at pt size
  have selector := (saved 9 rfl).trans call.savedSelector
  refine ⟨z, t, frame, fun i lo _ => keep i (by omega),
    (read_same _ _ (fun i lo hi => keep i (by omega))).trans cursor,
    (fields.keep saved).stored (fun i lo hi => keep i (by omega)),
    code.test image (hit.then_tail image (by decide) step) borrow ?_ ?_ ?_ ?_ selector⟩
  · rw [frame.sp]; omega
  · rw [frame.sp]
    exact fun k lo hi => h.stack k (by omega) (by omega)
  · rw [frame.sp]; exact pt
  rw [frame.sp]
  exact size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
