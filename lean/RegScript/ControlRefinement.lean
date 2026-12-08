import RegScript.Refinement

namespace RegScript.Refinement
open VM Wire

/-- Local obligations for a candidate interpreter that executes structured RegScript.
The equations describe the candidate's own control flow. The agreement fields
compare only primitive operations and state observations with the Lean VM. -/
structure ControlLaws (R : σ → Machine → Prop) (step : Step σ) where
  debit : σ → Nat → Option σ
  source : σ → Option Nat → UInt8 → Option Bytes
  debit_related : ∀ s t n, R s t → Option.Rel R (debit s n) (t.debit n)
  source_eq : ∀ s t iteration sel, R s t → source s iteration sel = t.source iteration sel
  atom_related : ∀ ctx frame offset header args s t, R s t →
    Option.Rel R (step ctx frame (.op offset header args) s)
      (VM.execInstr ctx frame (.op offset header args) t)
  branch : ∀ ctx frame sel yes no s t, R s t → step ctx frame (.branch sel yes no) s = (do
    let paid ← debit s 1
    match ← source paid frame.ordinals.head? sel with
    | [1] => execCode step ctx frame yes paid
    | [] => execCode step ctx frame no paid
    | _ => none)
  loop : ∀ ctx frame (count : UInt8) len body s t, R s t →
    step ctx frame (.loop count len body) s = (do
    let paid ← debit s 1
    guard (count.toNat ≥ 2 && len > 0)
    let ready ← debit paid (units len)
    (List.range count.toNat).foldlM (fun state i => execCode step ctx (frame.enter i) body state) ready)

private theorem foldlM_related (R : α → β → Prop) (left : α → ι → Option α)
    (right : β → ι → Option β)
    (h : ∀ i s t, R s t → Option.Rel R (left s i) (right t i))
    (indices : List ι) {s t} (st : R s t) :
    Option.Rel R (indices.foldlM left s) (indices.foldlM right t) := by
  induction indices generalizing s t with
  | nil => exact .some st
  | cons i rest ih =>
    simp only [List.foldlM_cons]
    exact bind_related (h i s t st) (fun _ _ related => ih related)

mutual
  private theorem code_related_of_control (R : σ → Machine → Prop) (step : Step σ)
      (laws : ControlLaws R step) (ctx : Context) (frame : ExecFrame)
      (code : List Instr) (s : σ) (t : Machine) (st : R s t) :
      Option.Rel R (execCode step ctx frame code s) (VM.execCode ctx frame code t) := by
    cases code with
    | nil => exact .some st
    | cons i rest =>
      simp only [Refinement.execCode, VM.execCode]
      apply bind_related (instr_related_of_control R step laws ctx frame i s t st)
      intro a b ab
      exact code_related_of_control R step laws ctx frame rest a b ab

  private theorem instr_related_of_control (R : σ → Machine → Prop) (step : Step σ)
      (laws : ControlLaws R step) (ctx : Context) (frame : ExecFrame)
      (i : Instr) (s : σ) (t : Machine) (st : R s t) :
      Option.Rel R (step ctx frame i s) (VM.execInstr ctx frame i t) := by
    cases i with
    | op offset header args => exact laws.atom_related ctx frame offset header args s t st
    | branch sel yes no =>
      rw [laws.branch ctx frame sel yes no s t st, VM.execInstr]
      apply bind_related (laws.debit_related s t 1 st)
      intro a b ab
      dsimp only
      rw [laws.source_eq a b _ sel ab]
      cases val : b.source frame.ordinals.head? sel with
      | none => exact .none
      | some v =>
        cases v with
        | nil => exact code_related_of_control R step laws ctx frame no a b ab
        | cons byte tail =>
          cases tail with
          | cons => simp
          | nil =>
            by_cases one : byte = 1
            · subst byte
              exact code_related_of_control R step laws ctx frame yes a b ab
            · simp [one]
    | loop count len body =>
      rw [laws.loop ctx frame count len body s t st, VM.execInstr]
      apply bind_related (laws.debit_related s t 1 st)
      intro a b ab
      by_cases valid : count.toNat ≥ 2 && len > 0
      · simp only [guard, valid, if_true, pure, bind, Option.bind, repeatBody]
        apply bind_related (laws.debit_related a b (units len) ab)
        intro a' b' ab'
        exact foldlM_related R _ _ (fun i => code_related_of_control R step laws ctx
          (frame.enter i) body) (List.range count.toNat) ab'
      · simp [guard, valid, failure, Alternative.failure]
end

/-- Atomic agreement propagates through every nested IF and REPEAT,
including failure, work charges and the ordinal of each loop iteration. -/
theorem instrAgrees_of_controlLaws (R : σ → Machine → Prop) (step : Step σ)
    (laws : ControlLaws R step) : InstrAgrees R step :=
  instr_related_of_control R step laws

end RegScript.Refinement
