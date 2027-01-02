import PolicyDataRead
import BatchWriteRoute
import CellWriteResidentRun
import CellWriteShadowRun

/-! The register guards in rs_write_value preserve the scalar copy arguments
  and return address through the start of the inlined cell writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

theorem Write.toCell (arg : Write domain v w pc policy m p bs)
    (path : Batch.RegisterPath (loadLinked text 0) writer cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel writer w m) (small : v 13 < 15) (bound : bs.length ≤ 520) :
    ∃ t, Write domain v t pc policy m p bs ∧
      Link.AtPC text domain s (fuel+2+3+2) cell t m := by
  obtain ⟨t, kept, same, done⟩ := path.enter image hit (arg.dest ▸ small) (arg.len ▸ bound)
  refine ⟨t, ⟨arg.toFrame.keep kept (fun _ _ _ => rfl), ?_, ?_, ?_, ?_, ?_, arg.value⟩, done⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact arg.link
  exact arg.machine
  exact arg.dest
  exact arg.ptr
  exact arg.len

theorem Write.cellStack (arg : Write domain v w pc policy m p bs)
    (hit : Link.AtPC text domain s fuel cell w m)
    (room : 48 ≤ base v) (mapped : Mapped domain 48 (base v-48)) :
    CellWrite.Stack domain w (policy+760) := by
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
    (run : Link.ThroughMoves text domain (CellWrite.Wrote text domain w (policy+760) a) s)
    (same : ∀ k, base v+592 ≤ k → k < v 2 → a k = m k) :
    Link.ThroughMoves text domain (fun back => Answer text domain back v pc a true) s := by
  apply run.map
  rintro back ⟨_, _, kept, one, done⟩
  exact code.finish layout image done (arg.toFrame.keep kept same) one

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
