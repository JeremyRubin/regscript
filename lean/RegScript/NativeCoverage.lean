import RegScript.ResidentReceipt

namespace RegScript.Native.Resident
open Host Wire

/-- An ordinary opcode in a decoded program, including either arm of an IF
and the body of a REPEAT. The offset and operand bytes belong to that opcode. -/
inductive ContainsAtom (pc : Nat) (header : UInt8) (args : Bytes) : List Instr → Prop where
  | here : ContainsAtom pc header args (.op pc header args :: rest)
  | tail : ContainsAtom pc header args rest → ContainsAtom pc header args (i :: rest)
  | yes : ContainsAtom pc header args a → ContainsAtom pc header args (.branch sel a b :: rest)
  | no : ContainsAtom pc header args b → ContainsAtom pc header args (.branch sel a b :: rest)
  | body : ContainsAtom pc header args code → ContainsAtom pc header args (.loop count len code :: rest)

private theorem compileCons (i : Instr) (rest : List Instr) :
    (compileCode (i :: rest)).isSome = ((compileInstr i).isSome && (compileCode rest).isSome) := by
  rw [compileCode]
  cases compileInstr i <;> cases compileCode rest <;> rfl

private theorem compileBranch (sel : UInt8) (a b : List Instr) :
    (compileInstr (.branch sel a b)).isSome = ((compileCode a).isSome && (compileCode b).isSome) := by
  rw [compileInstr]
  cases compileCode a <;> cases compileCode b <;> rfl

private theorem compileLoop (count : UInt8) (len : Nat) (body : List Instr) :
    (compileInstr (.loop count len body)).isSome = (compileCode body).isSome := by
  rw [compileInstr]
  cases compileCode body <;> rfl

/-- Eligibility depends only on the ordinary handlers required anywhere in the
tree. A program of any length composes once those handlers are available. -/
theorem compileCode_iff_atoms (code : List Instr) :
    (compileCode code).isSome ↔
      ∀ pc h args, ContainsAtom pc h args code → (compileInstr (.op pc h args)).isSome := by
  cases code with
  | nil =>
    constructor
    · intro _ _ _ _ member; cases member
    · intro _; rfl
  | cons i rest =>
    have tail := compileCode_iff_atoms rest
    cases i with
    | op pc h args =>
      rw [compileCons, Bool.and_eq_true]
      constructor
      · rintro ⟨head, restOk⟩ _ _ _ member
        cases member with
        | here => exact head
        | tail sub => exact tail.mp restOk _ _ _ sub
      · intro every
        exact ⟨every _ _ _ .here, tail.mpr (fun _ _ _ sub => every _ _ _ (.tail sub))⟩
    | branch sel a b =>
      have yes := compileCode_iff_atoms a
      have no := compileCode_iff_atoms b
      simp only [compileCons, compileBranch, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨ay, an⟩, ar⟩ _ _ _ member
        cases member with
        | yes sub => exact yes.mp ay _ _ _ sub
        | no sub => exact no.mp an _ _ _ sub
        | tail sub => exact tail.mp ar _ _ _ sub
      · intro every
        exact ⟨⟨yes.mpr (fun _ _ _ sub => every _ _ _ (.yes sub)),
          no.mpr (fun _ _ _ sub => every _ _ _ (.no sub))⟩,
          tail.mpr (fun _ _ _ sub => every _ _ _ (.tail sub))⟩
    | loop count len body =>
      have loop := compileCode_iff_atoms body
      simp only [compileCons, compileLoop, Bool.and_eq_true]
      constructor
      · rintro ⟨ab, ar⟩ _ _ _ member
        cases member with
        | body sub => exact loop.mp ab _ _ _ sub
        | tail sub => exact tail.mp ar _ _ _ sub
      · intro every
        exact ⟨loop.mpr (fun _ _ _ sub => every _ _ _ (.body sub)),
          tail.mpr (fun _ _ _ sub => every _ _ _ (.tail sub))⟩
termination_by sizeOf code

/-- To certify the resident transaction receipt on all inputs it suffices to
supply handlers for the ordinary instructions the scanner can actually emit. -/
theorem checkInput_of_scan_atoms
    (covered : ∀ wire code, scan wire = .program code →
      ∀ pc h args, ContainsAtom pc h args code → (compileInstr (.op pc h args)).isSome)
    (tx : Tx) (idx : UInt32) (witness : List Bytes) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (slots : Fin 7 → Bytes) :
    checkEnvelope (authenticate tx idx) witness lengthAt order payload slots =
      some (Receipt.ofLeaf (workBudget (witnessSize witness)) (Host.checkInput tx idx witness)) :=
  checkInput_of_eligible tx idx witness lengthAt order payload slots
    (fun e _ code _ parsed => (compileCode_iff_atoms code).mpr (covered e.program code parsed))

end RegScript.Native.Resident
