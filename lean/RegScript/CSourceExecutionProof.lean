import RegScript.CSourceVerifiedPasses

namespace RegScript.CSource.ExecutionProof
open Native Host VM Driver

/-- The execution pass shares one payload between steps. This includes
operand storage, both work counters, the host and persistent digest cache. -/
structure Engine (μ : Type) where
  install : Resident → μ
  observe : μ → Resident
  header : Context → Bytes → Step.Mode → Step.State μ → Option (Status × Step.State μ)

/-- A memory fault or an unexpected marker cannot implement a successful
or rejected step. Keep both visible until a defined execution is proved. -/
inductive Exit (μ : Type) where
  | fault
  | marker
  | complete (m : μ)

def transition (engine : Engine μ) (ctx : Context) (wire : Bytes) :
    Execute.WalkStep (Step.State μ) (Exit μ) := fun c =>
  match Step.call ⟨false, false⟩ (Step.withSourceRepeat (engine.header ctx wire)) c with
  | none => some (.inl .fault)
  | some (.invalid, _) => none
  | some (.marker, _) => some (.inl .marker)
  | some (.complete, t) => some (.inl (.complete t.payload))
  | some (.more, t) => some (.inr t)

def finalAgrees (engine : Engine μ) (ctx : Context) (budget : UInt32) : Exit μ → Machine → Prop
  | .complete m, logical => (engine.observe m).Valid ctx budget ∧ (engine.observe m).view = logical
  | _, _ => False

/-- The source driver has no artificial instruction bound. This is its
finite-return relation, including physical state effects along the way. -/
def Returns (engine : Engine μ) (slots : Driver.Scratch) (ctx : Context)
    (wire : Bytes) (m : Resident) (out : Option (Exit μ)) : Prop :=
  Execute.WalksTo (transition engine ctx wire) (ScanPass.start wire slots (engine.install m)) out

/-- Only local obligations. Every continuing opcode must reestablish the
same relation before the next opcode reads the workspace. -/
structure Simulation (engine : Engine μ) (slots : Driver.Scratch) (ctx : Context)
    (wire : Bytes) (m : Resident) (budget : UInt32) where
  relates : Step.State μ → Execute.State × Machine → Prop
  initial : relates (ScanPass.start wire slots (engine.install m))
    (⟨0, wire.length, [], []⟩, m.view)
  each : ∀ c t, relates c t → Option.Rel (Sum.LiftRel (finalAgrees engine ctx budget) relates)
    (transition engine ctx wire c) (Execute.executionStep ctx wire t)

/-- Local forward simulation yields a unique finite return, including
rejection, for every decoded program. No whole-execution premise is needed. -/
theorem returns_eq (engine : Engine μ) (slots : Driver.Scratch) (ctx : Context) (wire : Bytes)
    (m : Resident) (budget : UInt32) (code : List Wire.Instr) (parsed : Wire.scan wire = .program code)
    (size : wire.length ≤ 4000000) (proof : Simulation engine slots ctx wire m budget) :
    ∃ out, Returns engine slots ctx wire m out ∧
      Option.Rel (finalAgrees engine ctx budget) out (execCode ctx (.start wire code) code m.view) ∧
      ∀ other, Returns engine slots ctx wire m other → other = out := by
  obtain ⟨out, ran, same⟩ := Execute.sourceWalk_program ctx wire code parsed size
    (transition engine ctx wire) proof.relates _ proof.each proof.initial
  exact ⟨out, ran, same, fun _ other => other.deterministic ran⟩

private def ended (tag : Status) (t : Step.State μ) : Option (Exit μ) → Prop
  | none => tag = .invalid
  | some x => tag = .complete ∧ x = .complete t.payload

private theorem loop_trace (engine : Engine μ) (ctx : Context) (wire : Bytes)
    (fallback : Step.State μ → Status × Step.State μ) {initial out}
    (trace : Execute.WalksTo (transition engine ctx wire) initial out)
    (defined : ∀ x, out = some x → ∃ m, x = .complete m) :
    ∃ tag t, Runs ⟨true, .more, .outcome⟩ (fun s =>
      (Step.call ⟨false, false⟩ (Step.withSourceRepeat (engine.header ctx wire)) s).getD (fallback s))
      initial (tag, t) ∧
      ended tag t out := by
  induction trace with
  | @invalid s h =>
    unfold transition at h
    split at h <;> try contradiction
    rename_i t source
    exact ⟨.invalid, t, .stop (by simp [source]) rfl, rfl⟩
  | @complete s x h =>
    obtain ⟨m, rfl⟩ := defined x rfl
    unfold transition at h
    split at h <;> simp only [Option.some.injEq, Sum.inl.injEq, Exit.complete.injEq, reduceCtorEq] at h
    rename_i t source
    exact ⟨.complete, t, .stop (by simp [source]) rfl, rfl, congrArg Exit.complete h.symm⟩
  | @more s t out h _ ih =>
    unfold transition at h
    split at h <;> simp only [Option.some.injEq, Sum.inr.injEq, reduceCtorEq] at h
    rename_i next source
    subst next
    obtain ⟨tag, final, ran, last⟩ := ih defined
    exact ⟨tag, final, .again (tag := .more) (by simp [source]) rfl ran, last⟩

/-- The same return is realized by the imported unbounded C do/while,
without exhausting fuel or reading an undefined location. -/
theorem callsWalk (engine : Engine μ) (slots : Driver.Scratch) (ctx : Context) (wire : Bytes)
    (m : Resident) (budget : UInt32) (code : List Wire.Instr) (parsed : Wire.scan wire = .program code)
    (size : wire.length ≤ 4000000) (proof : Simulation engine slots ctx wire m budget)
    (fallback : Step.State μ → Status × Step.State μ) :
    ∃ tag t, CallsWalk (fun r => ScanPass.start wire slots (engine.install r)) (fun s =>
      (Step.call ⟨false, false⟩ (Step.withSourceRepeat (engine.header ctx wire)) s).getD (fallback s))
      m (tag, t) ∧
      (match execCode ctx (.start wire code) code m.view with
       | none => tag = .invalid
       | some st => tag = .complete ∧ (engine.observe t.payload).Valid ctx budget ∧
           (engine.observe t.payload).view = st) := by
  obtain ⟨out, ran, rel, _⟩ := returns_eq engine slots ctx wire m budget code parsed size proof
  generalize eq : execCode ctx (.start wire code) code m.view = result at rel ⊢
  cases rel with
  | none =>
    obtain ⟨tag, t, trace, last⟩ := loop_trace engine ctx wire fallback ran (by simp)
    exact ⟨tag, t, ⟨_, production_eq, trace⟩, last⟩
  | @some x y same =>
    cases x with
    | fault | marker => contradiction
    | complete m =>
      obtain ⟨tag, t, trace, last⟩ := loop_trace engine ctx wire fallback ran
        (by intro x h; cases h; exact ⟨_, rfl⟩)
      obtain ⟨last, eq⟩ := last
      cases eq
      exact ⟨tag, t, ⟨_, production_eq, trace⟩, last, same⟩

/-- Read the unique result of the operational relation as a function for
the public wrapper. The simulation theorem supplies termination and excludes
the two exceptional exits on all admitted execution paths. -/
noncomputable def execute (engine : Engine μ) (slots : Driver.Scratch) : VerifiedPasses.ExecuteCall :=
  fun ctx wire m => by
    classical
    exact if h : ∃ out, Returns engine slots ctx wire m out then
      match Classical.choose h with
      | some (.complete payload) => some (engine.observe payload)
      | _ => none
    else none

private theorem execute_eq (engine : Engine μ) (slots : Driver.Scratch) (ctx : Context)
    (wire : Bytes) (m : Resident) (budget : UInt32) (code : List Wire.Instr)
    (parsed : Wire.scan wire = .program code) (size : wire.length ≤ 4000000)
    (proof : Simulation engine slots ctx wire m budget) :
    Option.Rel (fun t logical => t.Valid ctx budget ∧ t.view = logical)
      (execute engine slots ctx wire m) (execCode ctx (.start wire code) code m.view) := by
  obtain ⟨out, ran, rel, unique⟩ := returns_eq engine slots ctx wire m budget code parsed size proof
  have exists_ : ∃ out, Returns engine slots ctx wire m out := ⟨_, ran⟩
  rw [execute, dif_pos exists_, unique _ (Classical.choose_spec exists_)]
  generalize eq : execCode ctx (.start wire code) code m.view = result at rel ⊢
  cases rel with
  | none => exact .none
  | @some x y same =>
    cases x with
    | fault | marker => contradiction
    | complete m => exact .some same

/-- From local state refinement to the public functional equality on all
transactions and witness items. The preflight, source loop, termination,
final-state checks and work accounting are discharged here. -/
theorem checkInput_eq (engine : Engine μ) (slots : Driver.Scratch) (scratch : Verify.Scratch)
    (bits : Nat) (abi : bits = 32 ∨ bits = 64) (dataPresent : Bytes → Bool)
    (tx : Tx) (idx : UInt32) (items : List Bytes)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (localProof : ∀ e ctx, admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      ∀ code, Wire.scan e.program = .program code →
      let budget := (571 : UInt32) + (witnessSize items).toUInt32
      Nonempty (Simulation engine slots ctx e.program
        (Verify.clearRegisters (scratch.start e.stream budget)) budget)) :
    Verify.run (VerifiedPasses.walks slots (execute engine slots)) scratch bits dataPresent
      (Verify.transactionAuth tx idx) items true =
      Receipt.ofLeaf (571 + witnessSize items) (Host.checkInput tx idx items) := by
  apply VerifiedPasses.checkInput_eq _ _ _ _ abi _ _ _ _ live
  intro e ctx admitted code parsed
  obtain ⟨sim⟩ := localProof e ctx admitted code parsed
  obtain ⟨rfl, bounded⟩ := Verify.admitted admitted
  exact execute_eq engine slots ctx e.program _ _ code parsed (Nat.le_trans e.program_le_size bounded) sim

/-- Extensional equality on all transaction inputs for a single
implementation whose local transition law is supplied at each admitted
program. Byte lists supply backed input spans on the public side. -/
theorem verifier_eq (engine : Engine μ) (slots : Driver.Scratch) (scratch : Verify.Scratch)
    (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (localProof : ∀ (tx : Tx) (idx : UInt32) (items : List Bytes) e ctx,
      admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      ∀ code, Wire.scan e.program = .program code →
      let budget := (571 : UInt32) + (witnessSize items).toUInt32
      Nonempty (Simulation engine slots ctx e.program
        (Verify.clearRegisters (scratch.start e.stream budget)) budget)) :
    (fun tx idx items => Verify.run (VerifiedPasses.walks slots (execute engine slots)) scratch
        bits (fun _ => true) (Verify.transactionAuth tx idx) items true) =
      (fun tx idx items => Receipt.ofLeaf (571 + witnessSize items) (Host.checkInput tx idx items)) := by
  funext tx idx items
  exact checkInput_eq engine slots scratch bits abi _ tx idx items (by simp) (localProof tx idx items)

end RegScript.CSource.ExecutionProof
