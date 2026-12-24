import PolicyDataRead
import BatchWriteRoute
import CellWriteResidentRun
import CellWriteShadowRun

/-! Follow the register arm of rs_write_value. Its tail call keeps
  MOVE's return address, so write_cell returns directly to the policy. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

private theorem Write.scratch {i x : Nat} (arg : Write domain v w pc policy m p bs)
    (scratch : i = 6 ∨ i = 14) : Write domain v (put w i x) pc policy m p bs := by
  rcases scratch with rfl|rfl <;>
    exact ⟨arg.toFrame.put _ _ (by decide), arg.link, arg.machine, arg.dest,
      arg.ptr, arg.len, arg.value⟩

theorem Write.toCell (arg : Write domain v w pc policy m p bs)
    (path : Batch.RegisterPath (loadLinked text 0) writer cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel writer w m) (small : v 13 < 15) (bound : bs.length ≤ 520) :
    ∃ t, Write domain v t pc policy m p bs ∧
      Link.AtPC text domain s (fuel+2+2+2+2) cell t m := by
  have first := path.push rv w
  dsimp only at first
  rw [if_pos (show w 11 ≠ put w 14 (rv.plus 0 15) 14 by
    rw [arg.dest]; change v 13 ≠ 15; omega)] at first
  let a := put w 14 (rv.plus 0 15)
  have step := hit.then_tail image (by decide) first
  have second := path.indexTest rv a
  dsimp only at second
  rw [show a 11 = v 13 from arg.dest, show put a 14 (rv.plus 0 14) 14 = 14 from rfl,
    if_neg (show ¬ 14 < v 13 by omega)] at second
  let b := put a 14 (rv.plus 0 14)
  have test := step.then_tail image (by decide) second
  have third := path.sizeTest rv b
  dsimp only at third
  rw [show b 13 = bs.length from arg.len, show put b 14 (rv.plus 0 520) 14 = 520 from rfl,
    if_neg (show ¬ 520 < bs.length by omega)] at third
  have jump := test.then_tail image (by decide) third
  obtain ⟨_, tail⟩ := Link.tailJump path.jump
  refine ⟨_, ?_, jump.then_tail image (by decide) (tail _)⟩
  unfold b a
  exact (((arg.scratch (.inr rfl)).scratch (.inr rfl)).scratch (.inr rfl)).scratch (.inl rfl)

theorem Write.cellStack (arg : Write domain v w pc policy m p bs)
    (hit : Link.AtPC text domain s fuel cell w m)
    (room : 64 ≤ base v) (mapped : Mapped domain 64 (base v-64)) :
    CellWrite.Stack domain w (policy+842) := by
  refine ⟨?_, arg.link, by rw [arg.sp]; exact room, by unfold CellWrite.base; rwa [arg.sp]⟩
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  have outside : i ∉ slots.map Prod.fst := by simp [slots]; omega
  rw [arg.fixed i quiet (by omega) outside]
  exact arg.stack.fits i

theorem Write.returned (arg : Write domain v w pc policy m p bs)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (run : Link.ThroughMoves text domain (CellWrite.Wrote text domain w (policy+842) a) s)
    (same : ∀ k, base v+576 ≤ k → k < v 2 → a k = m k) :
    Link.ThroughMoves text domain (fun back => Answer text domain back v pc a true) s := by
  apply run.map
  rintro back ⟨_, _, kept, one, done⟩
  exact code.finish layout image done (arg.toFrame.keep kept same) one

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
