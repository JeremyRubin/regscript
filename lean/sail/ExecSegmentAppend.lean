import ExecSegmentAppendFrame
import ExecSegmentChargeMath

/-! The signed comparison recognizes exactly selectors 128 through
  191. Both arms restore the outer reader before testing success. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

variable {i n ret loop : Nat} {route : Route}

theorem Nested.fits {atPC : Nat} (h : Nested route domain v w pc ret m i n)
    (hit : Link.AtPC text domain s fuel atPC w m) : ∀ j, w j < 2^64 := by
  obtain ⟨r, live, _, fixed, _⟩ := h.caller
  apply PolicyOp.Size.AtWord.fits hit h.stack.fits
  intro j far
  have quiet : volatile j = false := by simp [volatile]; omega
  exact (fixed j quiet (by omega) (by simp [appendSlots]; omega)).trans
    (live.fixed j quiet (by omega) (by cases route <;> simp [Route.form, Form.slots] <;> omega))

private theorem signTag (b : UInt8) :
    rv.signedKey (2^64-65) < rv.signedKey (srai (rv.left b.toNat 56) 56) ↔
      ¬ (128 ≤ b.toNat ∧ b.toNat < 192) :=
  (show ∀ d : Fin 256,
    rv.signedKey (2^64-65) < rv.signedKey (srai (rv.left d.val 56) 56) ↔
      ¬ (128 ≤ d.val ∧ d.val < 192) by decide +kernel) ⟨b.toNat, b.toNat_lt⟩

theorem AppendCode.enter (code : AppendCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (live : Live route domain v w pc m i n) (link : w 1 = address ret)
    (machine : w 10 = v 10) (tag : w 11 = b.toNat) (parts : w 12 = v 12)
    (ptr : w 13 = route.form.base v+route.form.delta) :
    let a := nestedSave route v w m
    ∃ t, Nested route domain v t pc ret a i n ∧ t 10 = v 10 ∧ t 11 = b.toNat ∧
      t 12 = v 12 ∧ t 13 = route.form.base v+route.form.delta ∧ Link.AtPC text domain s (fuel+3+4)
        (if 128 ≤ b.toNat ∧ b.toNat < 192 then start+7 else start+62) t a := by
  intro a
  have high := live.stack.fits 2
  have low := live.stack.room
  have := live.stack.top route.form
  have := route.form.bounds
  have top : route.spill v+16 = route.form.base v := by unfold Route.spill; omega
  let u := put w 2 (route.spill v)
  have pushed : Link.AtPC text domain s (fuel+3) (start+3) u a := by
    apply hit.then_segment image (by decide)
    rw [code.push, live.sp, show rv.plus (route.form.base v) (2^64-16) = route.spill v by
      simp only [rv, add, Route.spill]; omega]
    exact Link.Reaches.save (size := 16) (by omega) appendSlots.inside (.tail _ _ _ _)
  have fits := PolicyOp.Size.AtWord.fits hit live.stack.fits fun j far =>
    live.fixed j (by simp [volatile]; omega) (by omega) (by cases route <;> simp [Route.form, Form.slots] <;> omega)
  have held := live.keep (a := a) (.refl _)
    (fun _ lo _ => nestedSave.keep low (.inr lo))
  have saved : Nested route domain v u pc ret a i n :=
    ⟨live.stack, rfl, held.total, w, held, link, fun _ _ ne _ => if_neg ne,
      Link.saved_words (size := 16) fits appendSlots.inside (by decide)⟩
  refine ⟨choose rv u, ?_, machine, tag, parts, ptr, ?_⟩
  · unfold choose
    iterate 3 refine Nested.changeReg ?_ _ _ (by decide)
    exact saved
  apply pushed.then_segment image (by decide)
  rw [code.splitTag]
  dsimp only
  rw [show choose rv u 15 = 2^64-65 from rfl,
    show choose rv u 14 = srai (rv.left b.toNat 56) 56 by
      change srai (rv.left (w 11) 56) 56 = _; rw [tag]]
  simp only [signTag, ite_not]
  split <;> exact .tail _ _ _ _

theorem Nested.success (h : Nested route domain v w pc (loop+38) m i n)
    (code : AppendCode (loadLinked text 0) start)
    (select : SelectCode (loadLinked text 0) loop start route) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+76) w m) :
    ∃ k t, Live route domain v t pc m i n ∧ Link.AtPC text domain s k (loop+39) t m := by
  have done := hit.then_tail image (by decide) (code.done rv w)
  obtain ⟨t, live, ok, back⟩ := (h.changeReg 10 _ (by decide)).finish code image done
  have test := select.test rv t
  rw [ok, show put w 10 (rv.plus 0 1) 10 = 1 from rfl, if_neg (by decide)] at test
  exact ⟨_, t, live, back.then_tail image (by decide) test⟩

theorem Nested.failure (h : Nested route domain v w pc (loop+38) m i n)
    (code : AppendCode (loadLinked text 0) start)
    (select : SelectCode (loadLinked text 0) loop start route)
    (layout : Layout (loadLinked text 0) loop route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+77) w m) (no : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨t, live, ok, back⟩ := h.finish code image hit
  have test := select.test rv t
  rw [ok, no, if_pos rfl] at test
  exact live.toFrame.answer layout image (back.then_tail image (by decide) test) (ok.trans no)

theorem Nested.abort (h : Nested route domain v w pc (loop+38) m i n)
    (code : AppendCode (loadLinked text 0) start)
    (select : SelectCode (loadLinked text 0) loop start route)
    (layout : Layout (loadLinked text 0) loop route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+65) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (h.changeReg 10 _ (by decide)).failure code select layout image
    (hit.then_tail image (by decide) (code.fail rv w)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
