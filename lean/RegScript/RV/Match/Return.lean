import RegScript.RV.Match.Callback
import RegScript.RV.Match.Layout

/-! A returning visitor may clobber all caller-saved registers. Word 38
subtracts the emitted piece and selects the epilogue or next fragment. -/
namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 8192

theorem resume_visit {r s : Registers} {f out len dist n visitor ctx current pos : Nat}
    {tr : Trace} (called : VisitRequest s visitor ctx current pos n tr)
    (frame : CopyFrame r f out len s) (piece : s 8 = n) (offset : s 9 = dist)
    (fits : n ≤ len) (limit : len ≤ 4000000) :
    ∃ args, tr = .tail visitor args ∧ args 1 = address 38 ∧ args 10 = ctx ∧
      args 11 = pos/2048*2048 ∧ args 12 = current ∧ args 13 = pos+n-pos/2048*2048 ∧
      ∀ result, Restores args result → ∃ t,
        resume 93 args result = execute rv code 91 (if len = n then 207 else 40) t ∧
        CopyFrame r f out (len-n) t ∧ t 9 = dist := by
  cases tr <;> try contradiction
  rename_i target args
  obtain ⟨rfl, link, context, start, page, count, kept⟩ := called
  refine ⟨args, rfl, link, context, start, page, count, ?_⟩
  intro result restored
  have same : Restores s result := by
    intro i ne stable
    exact (restored i ne stable).trans (kept i (by simp [volatile] at stable; omega) ne)
  have saved : CopyFrame r f out len result := by
    apply frame.keep
    intro i keep
    unfold carried at keep
    exact same i (by omega) (by simp [volatile]; omega)
  refine ⟨put result 26 (len-n), ?_, ?_, (same 9 (by decide) (by decide)).trans offset⟩
  · exact (resume_at 93 result link (by decide)).trans
      (advance_resume (k := 91) ((same 8 (by decide) (by decide)).trans piece)
        saved.length fits limit)
  · exact saved.subtract (fun i _ ne => by rw [put, if_neg ne]) rfl

end RegScript.RVPagedMatch
