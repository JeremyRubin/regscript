import RegScript.CSource.Walk.Main

namespace RegScript.CSource.Walk

private theorem deterministic {step : σ → Driver.Status × σ} {l : Driver.Loop} {a : σ}
    {u v : Driver.Status × σ} (first : Driver.Runs l step a u) (second : Driver.Runs l step a v) : u = v := by
  induction first generalizing v with
  | stop f done => cases second with
    | stop g _ => grind
    | again g more _ => grind
  | again f more _ ih => cases second with
    | stop g done => grind
    | again g _ tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (f.symm.trans g)
      exact ih tail

theorem Returned.unique {step : σ → Option (Driver.Status × σ)} {s u v}
    (first : Walk.Returned step s u) (second : Walk.Returned step s v) : u = v := by
  cases u
  cases v
  simpa using deterministic first second

/-- Observe only a return from the source loop. Its termination and the
inaccessibility of an undefined step are proved on every reachable input. -/
noncomputable def result (p : α → Prop) : Option α := by
  classical
  exact if h : ∃ out,p out then some h.choose else none

theorem result_eq {p : α → Prop} {out : α} (h : p out)
    (unique : ∀ y,p y → y = out) : result p = some out := by
  classical
  have yes : ∃ v,p v := ⟨out,h⟩
  simp [result,yes,unique _ yes.choose_spec]

end RegScript.CSource.Walk
