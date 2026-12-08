/-!
A deliberately small executable RegScript model. The syntax is decoded rather
than wire bytes: framing, SUCCESS, work accounting, and authentication of the
committed leaf are outside this model. The operations below follow the
`READ`, `VERIFY_EQUAL`, and shared-state branch rules in register-script.md.
-/

namespace RegScript

abbrev Bytes := List UInt8
abbrev Register := Fin 15

structure State where
  registers : Register → Bytes := fun _ => []
  stream : Bytes := []
  resultStack : List Bytes := []
  altStack : List Bytes := []

inductive Source where
  | reg (r : Register)
  | byte (n : Fin 16)
  | zeros (n : Fin 16)
deriving Repr

def Source.value (s : Source) (st : State) : Bytes :=
  match s with
  | .reg r => st.registers r
  | .byte n => [UInt8.ofNat n.val]
  | .zeros n => List.replicate n.val 0

inductive Instruction where
  | read (dst : Register) (count : Nat)
  | verifyEqual (lhs : Register) (rhs : Source)
  | verifyLiteral (lhs : Register) (rhs : Bytes)
  | branchEqual (lhs : Register) (rhs : Source)
      (onEqual onUnequal : List Instruction)
deriving Repr

mutual
  def Instruction.run (i : Instruction) (st : State) : Option State :=
    match i with
    | .read dst count =>
        if count == 0 || count > 255 || count > st.stream.length then none
        else some { st with
          registers := fun r => if r = dst then st.stream.take count else st.registers r
          stream := st.stream.drop count }
    | .verifyEqual lhs rhs =>
        if st.registers lhs == rhs.value st then some st else none
    | .verifyLiteral lhs rhs =>
        if st.registers lhs == rhs then some st else none
    | .branchEqual lhs rhs yes no =>
        if st.registers lhs == rhs.value st then runProgram yes st
        else runProgram no st

  def runProgram (p : List Instruction) (st : State) : Option State :=
    match p with
    | [] => some st
    | i :: rest => do
        let st' ← i.run st
        runProgram rest st'
end

theorem runProgram_append (a b : List Instruction) (st : State) :
    runProgram (a ++ b) st = (runProgram a st).bind (runProgram b) := by
  induction a generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, runProgram]
      cases h : i.run st with
      | none => simp
      | some next => simpa [h] using ih next

/-- Normal exit requires the entire witness stream and both stacks consumed. -/
def Accepts (p : List Instruction) (st : State) : Prop :=
  ∃ final, runProgram p st = some final ∧
    final.stream = [] ∧ final.resultStack = [] ∧ final.altStack = []

/-- An arbitrary program's safety claim is a predicate on initial and final
states. Proofs can use `runProgram`, independent of how the program was made. -/
def Ensures (p : List Instruction) (pre : State → Prop)
    (post : State → State → Prop) : Prop :=
  ∀ initial final, pre initial → runProgram p initial = some final →
    post initial final

theorem ensures_seq {a b : List Instruction} {pre : State → Prop}
    {middle : State → State → Prop} {post : State → State → Prop}
    (ha : Ensures a pre middle)
    (hb : ∀ initial intermediate final,
      pre initial → middle initial intermediate →
      runProgram b intermediate = some final → post initial final) :
    Ensures (a ++ b) pre post := by
  intro initial final hpre hrun
  simp only [runProgram_append] at hrun
  cases hmid : runProgram a initial with
  | none => simp [hmid] at hrun
  | some intermediate =>
      have hm := ha initial intermediate hpre hmid
      exact hb initial intermediate final hpre hm (by simpa [hmid] using hrun)

theorem verify_literal_prefix (dst : Register) (expected : Bytes)
    (suffix : List Instruction) :
    Ensures (.verifyLiteral dst expected :: suffix) (fun _ => True)
      (fun initial _ => initial.registers dst = expected) := by
  intro initial final _ hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases h : initial.registers dst = expected
  · exact h
  · simp [h] at hrun

/-- A simple template consumes an exact-length witness and checks its bytes. -/
def literalTemplate (dst : Register) (expected : Bytes) : List Instruction :=
  [.read dst expected.length, .verifyLiteral dst expected]

theorem literalTemplate_sound (dst : Register) (expected : Bytes)
    (initial final : State)
    (hrun : runProgram (literalTemplate dst expected) initial = some final) :
    initial.stream.take expected.length = expected := by
  unfold literalTemplate at hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases hread : expected.length == 0 || expected.length > 255 ||
      expected.length > initial.stream.length
  · simp [hread] at hrun
  · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hcheck : initial.stream.take expected.length = expected
    · exact hcheck
    · simp [hcheck] at hrun

end RegScript
