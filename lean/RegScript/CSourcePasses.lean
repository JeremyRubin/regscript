import RegScript.CSourceDriver

namespace RegScript.CSource.Driver
open Native Native.Execute Wire VM

def scanTag : PreflightResult → Status
  | .malformed => .invalid
  | .complete => .complete
  | .marker => .marker

/-- Interface for a scan-mode implementation of walk_step. A continuing
call must restore the relation for the next physical cursor and frame stack. -/
def ScanStepAgrees (wire : Bytes) (step : σ → Status × σ) (R : σ → Scan.State → Prop) : Prop :=
  ∀ c s, R c s → match Scan.step wire s with
    | .inl result => (step c).1 = scanTag result
    | .inr t => (step c).1 = .more ∧ R (step c).2 t

private theorem scanTrace (wire : Bytes) (step : σ → Status × σ) (R : σ → Scan.State → Prop)
    (each : ScanStepAgrees wire step R) (fuel : Nat) {s c tag} (initial : R c s)
    (done_ : Scan.run wire fuel s = some tag) :
    ∃ t, Runs ⟨true, .more, .outcome⟩ step c (scanTag tag, t) := by
  induction fuel generalizing s c with
  | zero => cases done_
  | succ fuel ih =>
    have law := each c s initial
    rw [Scan.run] at done_
    cases h : Scan.step wire s with
    | inl ended =>
      rw [h] at law done_
      cases done_
      have eq : step c = (scanTag tag, (step c).2) := Prod.ext law rfl
      exact ⟨_, .stop eq (by cases tag <;> rfl)⟩
    | inr next =>
      rw [h] at law done_
      have eq : step c = (.more, (step c).2) := Prod.ext law.1 rfl
      obtain ⟨t, rest⟩ := ih law.2 done_
      exact ⟨t, .again eq rfl rest⟩

/-- Every wire gets the exact scanner tag through the source-imported driver,
given a local refinement of its external step call and its initial state. -/
theorem scan_of_steps (wire : Bytes) (start : ι → σ) (step : σ → Status × σ) (input : ι)
    (R : σ → Scan.State → Prop) (each : ScanStepAgrees wire step R)
    (initial : R (start input) (Scan.initial wire)) :
    ∃ t, CallsWalk start step input (scanTag (PreflightResult.ofScan (scan wire)), t) := by
  obtain ⟨t, ran⟩ := scanTrace wire step R each _ initial (Scan.classify_eq wire)
  exact ⟨t, _, production_eq, ran⟩

def scanStart (wire : Bytes) (scratch : Scratch) : Scan.State :=
  ((startWalk wire scratch).scanView).get (by rw [(startWalk_initial wire scratch).1]; rfl)

/-- The external call is instantiated with the proved absolute-cursor scanner. -/
def modelScanStep (wire : Bytes) (s : Scan.State) : Status × Scan.State :=
  match Scan.step wire s with
  | .inl tag => (scanTag tag, s)
  | .inr t => (.more, t)

theorem scan_model (wire : Bytes) (scratch : Scratch) :
    ∃ t, CallsWalk (scanStart wire) (modelScanStep wire) scratch
      (scanTag (PreflightResult.ofScan (scan wire)), t) := by
  apply scan_of_steps wire _ _ _ Eq _ (by rfl)
  intro c _ h
  subst c
  unfold modelScanStep
  cases Scan.step wire _ <;> simp

/-- The execution-pass counterpart includes the full reference successor
machine or rejection. Each step may use an arbitrary C workspace model. -/
theorem execute_of_steps (ctx : Context) (wire : Bytes) (code : List Instr)
    (parsed : scan wire = .program code) (size : wire.length ≤ 4000000)
    (start : ι → σ) (step : σ → Status × σ) (input : ι)
    (R : σ → State × Machine → Prop) (F : Status × σ → Machine → Prop)
    (each : ∀ c t, R c t → Option.Rel (Sum.LiftRel F R) (asWalkStep step c) (executionStep ctx wire t))
    {st : Machine} (initial : R (start input) (⟨0, wire.length, [], []⟩, st)) :
    ∃ final, CallsWalk start step input final ∧
      Option.Rel F (observe final) (execCode ctx (.start wire code) code st) := by
  obtain ⟨r, ran, result⟩ := sourceWalk_program ctx wire code parsed size (asWalkStep step) R F each initial
  obtain ⟨final, trace, h⟩ := (walk_iff start step input r).mpr ran
  exact ⟨final, trace, h.symm ▸ result⟩

def executeStart (wire : Bytes) (st : Machine) (scratch : Scratch) : State × Machine :=
  (((startWalk wire scratch).executeView).get (by rw [(startWalk_initial wire scratch).2.1]; rfl), st)

/-- The external call uses the physical Lean executor. Rejection discards the
scratch state; completion exposes the full machine including remaining work. -/
def modelExecuteStep (ctx : Context) (wire : Bytes) (s : State × Machine) : Status × (State × Machine) :=
  match executionStep ctx wire s with
  | none => (.invalid, s)
  | some (.inl machine) => (.complete, s.1, machine)
  | some (.inr next) => (.more, next)

theorem execute_model (ctx : Context) (wire : Bytes) (code : List Instr)
    (parsed : scan wire = .program code) (size : wire.length ≤ 4000000) (st : Machine) (scratch : Scratch) :
    ∃ final, CallsWalk (executeStart wire st) (modelExecuteStep ctx wire) scratch final ∧
      match execCode ctx (.start wire code) code st with
      | none => final.1 = .invalid
      | some machine => final.1 = .complete ∧ final.2.2 = machine := by
  let F (r : Status × (State × Machine)) (m : Machine) := r.1 = .complete ∧ r.2.2 = m
  have each : ∀ c t, c = t → Option.Rel (Sum.LiftRel F Eq)
      (asWalkStep (modelExecuteStep ctx wire) c) (executionStep ctx wire t) := by
    rintro c _ rfl
    cases h : executionStep ctx wire c with
    | none => simp [modelExecuteStep, asWalkStep, h]
    | some val =>
      cases val with
      | inl m => simp only [modelExecuteStep, asWalkStep, h]; exact .some (.inl ⟨rfl, rfl⟩)
      | inr n => simp only [modelExecuteStep, asWalkStep, h]; exact .some (.inr rfl)
  obtain ⟨final, ran, result⟩ := execute_of_steps ctx wire code parsed size (executeStart wire st)
    (modelExecuteStep ctx wire) scratch Eq F each (by rfl)
  refine ⟨final, ran, ?_⟩
  cases h : execCode ctx (.start wire code) code st <;> rw [h] at result
  · by_cases invalid : final.1 = .invalid
    · exact invalid
    · simp [observe, invalid] at result
  · by_cases invalid : final.1 = .invalid
    · simp [observe, invalid] at result
    · simpa [observe, invalid, F] using result

end RegScript.CSource.Driver
