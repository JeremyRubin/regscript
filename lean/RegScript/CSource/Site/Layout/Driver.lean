import RegScript.CSource.Site.Layout.Callback

namespace RegScript.CSource.ReleaseLayout
open Driver

private theorem source_loop (d : Directory) (wire : Bytes) (fuel : Nat) (c t : Step.State μ)
    (ok : run d wire fuel c = some t) :
    Walk.Returned (step d wire) c (.complete,t) := by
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
        cases ok; exact .stop (tag := .complete) (Walk.advance_some act) rfl
      | more => exact .again (tag := .more) (Walk.advance_some act) rfl (ih u ok)

/-- A returned site index has a defined trace of the imported loop. -/
theorem query_calls (d : Directory) (scratch : Driver.Scratch) (c : Step.State μ) (idx : Nat)
    (ok : query d scratch c = some idx) :
    ∃ t, Walk.Returned (step d d.main) (start d.main scratch c.pos.toUInt32 c) (.complete,t) ∧
      t.layout.result.toNat = idx := by
  unfold query at ok
  cases rd : run d d.main (74*d.main.length+2) (start d.main scratch c.pos.toUInt32 c) with
  | none => rw [rd] at ok; cases ok
  | some t =>
    rw [rd] at ok
    exact ⟨t,source_loop d d.main _ _ _ rd,Option.some.inj ok⟩

end RegScript.CSource.ReleaseLayout
