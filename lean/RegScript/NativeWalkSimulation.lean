import RegScript.NativeExecuteCorrect

namespace RegScript.Native.Execute
open Wire VM

/-- One pass through the C driver's loop can reject, complete, or return
WALK_MORE with the next cursor, saved frames and machine. -/
abbrev WalkStep (σ final : Type) := σ → Option (Sum final σ)

private def dispatch (ctx : Context) (wire : Bytes) (s : State) (st : Machine)
    (more : State → Machine → Option α) (complete : Machine → Option α) : Option α :=
  if s.pc = s.limit then
    match s.frames with
    | [] => complete st
    | f :: fs => more (resume s f fs) st
  else
    match rangeBytes wire s.pc s.limit with
    | [] => none
    | header :: tail => do
      let paid ← st.debit 1
      match CHeader.fromAction header tail with
      | none | some .success => none
      | some (.op args _) =>
        let next ← Walker.stepWithSite (Native.selectAt wire s.ordinals s.pc) ctx
          s.ordinals s.pc header args paid
        more {s with pc := s.pc + 1 + args.length} next
      | some (.loop count body _) =>
        guard (loops s.frames < 4 && count.toNat ≥ 2 && body.length > 0)
        let ready ← paid.debit (units body.length)
        let start := s.pc + 3
        let stop := start + body.length
        let f : Saved := ⟨s.limit, stop, s.ordinals.headD 0, body.length, count.toNat⟩
        more ⟨start, stop, f :: s.frames, 0 :: s.ordinals⟩ ready
      | some (.branch sel size yes no _) =>
        guard (ifs s.frames < 32)
        let start := s.pc + size
        let split := start + yes.length
        let stop := split + no.length
        let fs := (⟨s.limit, stop, 0, 0, 0⟩ : Saved) :: s.frames
        match ← paid.source s.ordinals.head? sel with
        | [1] => more ⟨start, split, fs, s.ordinals⟩ paid
        | [] => more ⟨split, stop, fs, s.ordinals⟩ paid
        | _ => none

def executionStep (ctx : Context) (wire : Bytes) : WalkStep (State × Machine) Machine :=
  fun (s, st) => dispatch ctx wire s st (fun t m => some (.inr (t, m))) (fun m => some (.inl m))

private theorem run_unfold (ctx : Context) (wire : Bytes) (s : State) (st : Machine) :
    run ctx wire s st = dispatch ctx wire s st (run ctx wire) some := by
  rw [run.eq_1]
  unfold dispatch
  by_cases done : s.pc = s.limit
  · rw [dif_pos done, if_pos done]
    split <;> rename_i e <;> simp [e]
  · rw [dif_neg done, if_neg done]
    split <;> rename_i e
    · simp [e]
    · rw [e]
      simp only
      congr 1
      funext paid
      split <;> rename_i h <;> simp [h]
      congr 1

/-- A finite execution of the do/while loop that repeats on WALK_MORE. -/
inductive WalksTo (step : WalkStep σ final) : σ → Option final → Prop where
  | invalid {s} : step s = none → WalksTo step s none
  | complete {s v} : step s = some (.inl v) → WalksTo step s (some v)
  | more {s t r} : step s = some (.inr t) → WalksTo step t r → WalksTo step s r

/-- The driver publishes a unique outcome for each start state. -/
theorem WalksTo.deterministic {step : WalkStep σ final} {s r₁ r₂}
    (first : WalksTo step s r₁) (second : WalksTo step s r₂) : r₁ = r₂ := by
  induction first generalizing r₂ with
  | invalid last => cases second <;> simp_all
  | complete last => cases second <;> simp_all
  | more next _ ih =>
    cases second with
    | invalid last => simp_all
    | complete last => simp_all
    | more other tail =>
      rw [next] at other
      cases other
      exact ih tail

private theorem WalksTo.of_step {step : WalkStep σ final} {s r}
    (h : match step s with
      | none => r = none
      | some (.inl v) => r = some v
      | some (.inr t) => WalksTo step t r) : WalksTo step s r := by
  cases e : step s with
  | none => simp only [e] at h; exact h ▸ .invalid e
  | some out =>
    cases out with
    | inl v => simp only [e] at h; exact h ▸ .complete e
    | inr t => simp only [e] at h; exact .more e h

/-- Every physical execution terminates, with exactly the result of the
well-founded byte walker. This includes saved-frame resumption steps. -/
theorem executionStep_terminates (ctx : Context) (wire : Bytes) (s : State) (st : Machine) :
    WalksTo (executionStep ctx wire) (s, st) (run ctx wire s st) := by
  induction s, st using run.induct wire with
  | case1 s st atEnd empty =>
    apply WalksTo.of_step
    rw [run_unfold]
    simp [executionStep, dispatch, atEnd, empty]
  | case2 s st atEnd f fs stack ih =>
    apply WalksTo.of_step
    rw [run_unfold]
    simpa [executionStep, dispatch, atEnd, stack] using ih
  | case3 s st inside empty =>
    apply WalksTo.of_step
    rw [run_unfold]
    simp [executionStep, dispatch, inside, empty]
  | case4 s st inside header tail bytes op loop yes no =>
    apply WalksTo.of_step
    rw [run_unfold]
    simp only [executionStep, dispatch, inside, ↓reduceIte, bytes]
    cases charge : st.debit 1 with
    | none => rfl
    | some paid =>
      simp only [bind, Option.bind_some]
      cases frameEq : CHeader.fromAction header tail with
      | none => rfl
      | some frame =>
        cases frame with
        | success => rfl
        | op args rest =>
          simp only
          cases body : Walker.stepWithSite (Native.selectAt wire s.ordinals s.pc) ctx
              s.ordinals s.pc header args paid with
          | none => rfl
          | some next => exact op args rest frameEq next
        | loop count body rest =>
          simp only
          cases (guard (loops s.frames < 4 && count.toNat ≥ 2 && body.length > 0) : Option Unit) with
          | none => rfl
          | some passed =>
            simp only [Option.bind_some]
            cases paid.debit (units body.length) with
            | none => rfl
            | some ready => exact loop count body rest frameEq ready
        | branch sel size yesBytes noBytes rest =>
          simp only
          cases (guard (ifs s.frames < 32) : Option Unit) with
          | none => rfl
          | some passed =>
            simp only [Option.bind_some]
            cases paid.source s.ordinals.head? sel with
            | none => rfl
            | some value =>
              cases value with
              | nil => exact no paid sel size yesBytes noBytes rest frameEq
              | cons x xs =>
                by_cases one : x = 1
                · subst x
                  cases xs with
                  | nil => exact yes paid sel size yesBytes noBytes rest frameEq
                  | cons => rfl
                · simp [one]

private theorem WalksTo.transfer {target : WalkStep τ value} (source : WalkStep σ result)
    (R : σ → τ → Prop) (F : result → value → Prop)
    (localStep : ∀ c t, R c t → Option.Rel (Sum.LiftRel F R) (source c) (target t))
    {t out} (trace : WalksTo target t out) {c} (related : R c t) :
    ∃ r, WalksTo source c r ∧ Option.Rel F r out := by
  induction trace generalizing c with
  | invalid last =>
    have same := localStep _ _ related
    rw [last] at same
    generalize e : source c = got at same
    cases same
    exact ⟨none, .invalid e, .none⟩
  | complete last =>
    have same := localStep _ _ related
    rw [last] at same
    generalize e : source c = got at same
    cases same with
    | some h =>
      cases h with
      | inl final => exact ⟨_, .complete e, .some final⟩
  | more next _ ih =>
    have same := localStep _ _ related
    rw [next] at same
    generalize e : source c = got at same
    cases same with
    | some h =>
      cases h with
      | inr successor =>
        obtain ⟨r, ran, final⟩ := ih successor
        exact ⟨r, .more e ran, final⟩

/-- A source execution pass that implements the single physical transition
terminates with the decoded VM's full result on every admitted program.
The implementation state can include its C memory and saved frames. A
rejection must agree on that step; success relates the completed machines. -/
theorem sourceWalk_program (ctx : Context) (wire : Bytes) (code : List Instr)
    (parsed : scan wire = .program code) (size : wire.length ≤ 4000000)
    (source : WalkStep σ result) (R : σ → State × Machine → Prop) (F : result → Machine → Prop)
    (localStep : ∀ c t, R c t →
      Option.Rel (Sum.LiftRel F R) (source c) (executionStep ctx wire t))
    {c st} (initial : R c (⟨0, wire.length, [], []⟩, st)) :
    ∃ r, WalksTo source c r ∧ Option.Rel F r (execCode ctx (.start wire code) code st) := by
  rw [← run_program ctx wire code st parsed size]
  exact (executionStep_terminates ctx wire _ st).transfer source R F localStep initial

end RegScript.Native.Execute
