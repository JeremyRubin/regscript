import RegScript.CSourceReleaseLayoutCallback

namespace RegScript.CSource.ReleaseLayout
open Driver

private theorem source_loop (d : Directory) (wire : Bytes) (fuel : Nat) (c t : Step.State μ)
    (ok : run d wire fuel c = some t) (fallback : Step.State μ → Driver.Status × Step.State μ) :
    Driver.Runs ⟨true,.more,.outcome⟩ (fun s => (step d wire s).getD (fallback s)) c (.complete,t) := by
  induction fuel generalizing c with
  | zero => cases ok
  | succ n ih =>
    rw [run] at ok
    cases act : step d wire c with
    | none => rw [act] at ok; cases ok
    | some v =>
      obtain ⟨tag,u⟩ := v
      rw [act] at ok
      cases tag with
      | invalid | marker => cases ok
      | complete =>
        cases ok; exact .stop (tag := .complete) (by simp [act]) rfl
      | more => exact .again (tag := .more) (by simp [act]) rfl (ih u ok)

/-- A returned numeric query is realized by the imported C do/while,
independently of the arbitrary fallback at undefined helper calls. -/
theorem query_calls (d : Directory) (scratch : Driver.Scratch) (c : Step.State μ) (idx : Nat)
    (ok : query d scratch c = some idx) (fallback : Step.State μ → Driver.Status × Step.State μ) :
    ∃ t, Driver.CallsWalk (fun (_ : Unit) => start d.main scratch c.pos.toUInt32 c)
        (fun s => (step d d.main s).getD (fallback s)) () (.complete,t) ∧ t.layout.result.toNat = idx := by
  unfold query at ok
  cases rd : run d d.main (74*d.main.length+2) (start d.main scratch c.pos.toUInt32 c) with
  | none => rw [rd] at ok; cases ok
  | some t =>
    rw [rd] at ok
    exact ⟨t,⟨_,Driver.production_eq,source_loop d d.main _ _ _ rd fallback⟩,Option.some.inj ok⟩

end RegScript.CSource.ReleaseLayout
