import RegScript.ReleaseSiteShape

namespace RegScript.ReleaseSite
open ReleaseControl VM

/-- A header selected by execution, with its enclosing loop ordinals in
physical outermost-first order. Conditional frames contribute no ordinal. -/
inductive Focus (pc : Nat) : List Nat → List Instr → Prop where
  | here (a rest) : Focus pc [] (.atom pc a :: rest)
  | tail (i) {ords rest} (found : Focus pc ords rest) : Focus pc ords (i :: rest)
  | left {ords yes} (sel no rest) (found : Focus pc ords yes) : Focus pc ords (.branch sel yes no :: rest)
  | right {ords no} (sel yes rest) (found : Focus pc ords no) : Focus pc ords (.branch sel yes no :: rest)
  | loop {ords body} (n size rest ord) (found : Focus pc ords body) :
      Focus pc (ord :: ords) (.loop n size body :: rest)

private theorem append_left {a b : SiteLayout} (hit : ∃ i, a.index = some i) :
    ∃ i, (a.append b).index = some i := by
  obtain ⟨i,h⟩ := hit
  simp [SiteLayout.append,h]

private theorem append_right {a b : SiteLayout} (hit : ∃ i, b.index = some i) :
    ∃ i, (a.append b).index = some i := by
  obtain ⟨i,h⟩ := hit
  cases x : a.index <;> simp [SiteLayout.append,x,h]

theorem Focus.selected {pc ords code} (hit : Focus pc ords code) :
    ∃ i, (codeLayout pc ords (layoutCode code)).index = some i := by
  induction hit with
  | here a rest =>
    cases a <;> simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append]
  | tail a _ ih => exact append_right ih
  | left sel no rest found ih =>
    exact append_left (append_right (append_left ih))
  | right sel yes rest found ih =>
    exact append_left (append_right (append_right ih))
  | loop n size rest ord found ih =>
    apply append_left
    obtain ⟨i,eq⟩ := ih
    simp [layoutInstr,instrLayout,eq]

theorem Focus.siteAt {d : Directory} {code : List Instr} (parsed : scan d false d.main = .code code)
    {pc ords} (hit : Focus pc ords.reverse code) : ∃ i, siteAt d ords pc = some i := by
  rw [siteAt_eq d code parsed]
  exact hit.selected

end RegScript.ReleaseSite
