/-!
A deliberately small executable RegScript model. The syntax is decoded rather
than wire bytes: framing, SUCCESS, work accounting, and authentication of the
committed leaf are outside this model. The operations below follow the
`READ`, `VERIFY_EQUAL`, and shared-state branch rules in register-script.md.
-/

namespace RegScript

abbrev Bytes := List UInt8
abbrev Register := Fin 15

inductive Curve where
  | secp256k1
  | p521
deriving DecidableEq, Repr

structure State where
  registers : Register → Bytes := fun _ => []
  stream : Bytes := []
  resultStack : List Bytes := []
  altStack : List Bytes := []
  transactionDigest : Bytes := []
  curve : Curve := .p521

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

/-- Bitcoin Script false includes zero encodings and negative zero. -/
def scriptTruthy (value : Bytes) : Bool :=
  !(value.all (· == 0) ||
    match value.reverse with
    | 0x80 :: rest => rest.all (· == 0)
    | _ => false)

/-- Cryptographic primitives are inputs to the VM model. Proofs about a
concrete hash implementation require a separate refinement theorem. -/
structure Primitives where
  sha256 : Bytes → Bytes
  hash160 : Bytes → Bytes
  schnorrVerify : Curve → Bytes → Bytes → Bytes → Bool

inductive Instruction where
  | read (dst : Register) (count : Nat)
  | sha256 (dst input : Register) (outLength : Nat)
  | hash160 (dst input : Register)
  | loadCurve (curve : Curve)
  | sighash (dst : Register)
  | schnorr (dst key signature message : Register)
  | verify (source : Source)
  | verifyEqual (lhs : Register) (rhs : Source)
  | verifyLiteral (lhs : Register) (rhs : Bytes)
  | ifExact (condition : Source)
      (onTrue onFalse : List Instruction)
deriving Repr

mutual
  def Instruction.run (primitives : Primitives) (i : Instruction)
      (st : State) : Option State :=
    match i with
    | .read dst count =>
        if count == 0 || count > 255 || count > st.stream.length then none
        else some { st with
          registers := fun r => if r = dst then st.stream.take count else st.registers r
          stream := st.stream.drop count }
    | .sha256 dst input outLength =>
        if outLength == 0 || outLength > 32 ||
            (st.registers input).length > 1024 then none
        else some { st with registers :=
          (fun r => if r = dst then (primitives.sha256 (st.registers input)).take outLength
            else st.registers r) }
    | .hash160 dst input =>
        if (st.registers input).length > 520 then none
        else some { st with registers :=
          (fun r => if r = dst then (primitives.hash160 (st.registers input)).take 20
            else st.registers r) }
    | .loadCurve curve => some { st with curve }
    | .sighash dst =>
        some { st with registers := fun r =>
          if r = dst then st.transactionDigest else st.registers r }
    | .schnorr dst key signature message =>
        let valid := primitives.schnorrVerify st.curve (st.registers key)
          (st.registers signature) (st.registers message)
        some { st with registers := fun r =>
          if r = dst then (if valid then [1] else []) else st.registers r }
    | .verify source =>
        if scriptTruthy (source.value st) then some st else none
    | .verifyEqual lhs rhs =>
        if st.registers lhs == rhs.value st then some st else none
    | .verifyLiteral lhs rhs =>
        if st.registers lhs == rhs then some st else none
    | .ifExact condition yes no =>
        let value := condition.value st
        if value == [1] then runProgram primitives yes st
        else if value == [] then runProgram primitives no st
        else none

  def runProgram (primitives : Primitives) (p : List Instruction)
      (st : State) : Option State :=
    match p with
    | [] => some st
    | i :: rest => do
        let st' ← i.run primitives st
        runProgram primitives rest st'
end

theorem runProgram_append (primitives : Primitives) (a b : List Instruction)
    (st : State) :
    runProgram primitives (a ++ b) st =
      (runProgram primitives a st).bind (runProgram primitives b) := by
  induction a generalizing st with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, runProgram]
      cases h : i.run primitives st with
      | none => simp
      | some next => simpa [h] using ih next

/-- Normal exit requires the entire witness stream and both stacks consumed. -/
def Accepts (primitives : Primitives) (p : List Instruction)
    (st : State) : Prop :=
  ∃ final, runProgram primitives p st = some final ∧
    final.stream = [] ∧ final.resultStack = [] ∧ final.altStack = []

/-- An arbitrary program's safety claim is a predicate on initial and final
states. Proofs can use `runProgram`, independent of how the program was made. -/
def Ensures (primitives : Primitives) (p : List Instruction) (pre : State → Prop)
    (post : State → State → Prop) : Prop :=
  ∀ initial final, pre initial → runProgram primitives p initial = some final →
    post initial final

theorem ensures_seq {primitives : Primitives} {a b : List Instruction}
    {pre : State → Prop}
    {middle : State → State → Prop} {post : State → State → Prop}
    (ha : Ensures primitives a pre middle)
    (hb : ∀ initial intermediate final,
      pre initial → middle initial intermediate →
      runProgram primitives b intermediate = some final → post initial final) :
    Ensures primitives (a ++ b) pre post := by
  intro initial final hpre hrun
  simp only [runProgram_append] at hrun
  cases hmid : runProgram primitives a initial with
  | none => simp [hmid] at hrun
  | some intermediate =>
      have hm := ha initial intermediate hpre hmid
      exact hb initial intermediate final hpre hm (by simpa [hmid] using hrun)

theorem ifExact_rejects_nonboolean (primitives : Primitives)
    (condition : Source) (yes no suffix : List Instruction)
    (initial : State)
    (htrue : condition.value initial ≠ [1])
    (hfalse : condition.value initial ≠ []) :
    runProgram primitives (.ifExact condition yes no :: suffix) initial = none := by
  simp [runProgram, Instruction.run, htrue, hfalse]

/-- Both arms can be analyzed independently for an arbitrary `IF` body. -/
theorem ensures_ifExact (primitives : Primitives)
    (condition : Source) (yes no : List Instruction)
    (pre : State → Prop) (post : State → State → Prop)
    (hy : Ensures primitives yes
      (fun st => pre st ∧ condition.value st = [1]) post)
    (hn : Ensures primitives no
      (fun st => pre st ∧ condition.value st = []) post) :
    Ensures primitives [.ifExact condition yes no] pre post := by
  intro initial final hpre hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases htrue : condition.value initial = [1]
  · simp [htrue] at hrun
    exact hy initial final ⟨hpre, htrue⟩ hrun
  · by_cases hfalse : condition.value initial = []
    · simp [hfalse] at hrun
      exact hn initial final ⟨hpre, hfalse⟩ hrun
    · simp [htrue, hfalse] at hrun

theorem verify_literal_prefix (primitives : Primitives) (dst : Register)
    (expected : Bytes)
    (suffix : List Instruction) :
    Ensures primitives (.verifyLiteral dst expected :: suffix) (fun _ => True)
      (fun initial _ => initial.registers dst = expected) := by
  intro initial final _ hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases h : initial.registers dst = expected
  · exact h
  · simp [h] at hrun

/-- A simple template consumes an exact-length witness and checks its bytes. -/
def literalTemplate (dst : Register) (expected : Bytes) : List Instruction :=
  [.read dst expected.length, .verifyLiteral dst expected]

theorem literalTemplate_sound (primitives : Primitives) (dst : Register)
    (expected : Bytes)
    (initial final : State)
    (hrun : runProgram primitives (literalTemplate dst expected) initial = some final) :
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

/-- The digest is a parameter, so the same proof applies to every 32-byte
hash. The cryptographic meaning of `sha256` belongs to its refinement. -/
def hashlockTemplate (input output : Register) (count : Nat)
    (digest : Bytes) : List Instruction :=
  [.read input count, .sha256 output input digest.length,
    .verifyLiteral output digest]

theorem hashlockTemplate_sound (primitives : Primitives)
    (input output : Register) (count : Nat) (digest : Bytes)
    (initial final : State)
    (hrun : runProgram primitives
      (hashlockTemplate input output count digest) initial = some final) :
    (primitives.sha256 (initial.stream.take count)).take digest.length = digest := by
  unfold hashlockTemplate at hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases hread : count == 0 || count > 255 || count > initial.stream.length
  · simp [hread] at hrun
  · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hhash : digest.length == 0 || digest.length > 32 ||
        (initial.stream.take count).length > 1024
    · have hbad : (digest = [] ∨ 32 < digest.length) ∨
          1024 < min count initial.stream.length := by
        simpa [List.length_take] using hhash
      simp [hbad] at hrun
    · have hgood : ¬ ((digest = [] ∨ 32 < digest.length) ∨
          1024 < min count initial.stream.length) := by
        simpa [List.length_take] using hhash
      simp [hgood] at hrun
      by_cases hcheck : (primitives.sha256 (initial.stream.take count)).take digest.length = digest
      · exact hcheck
      · simp [hcheck] at hrun

theorem hashlockTemplate_final_stream (primitives : Primitives)
    (input output : Register) (count : Nat) (digest : Bytes)
    (initial final : State)
    (hrun : runProgram primitives
      (hashlockTemplate input output count digest) initial = some final) :
    final.stream = initial.stream.drop count := by
  unfold hashlockTemplate at hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases hread : count == 0 || count > 255 || count > initial.stream.length
  · simp [hread] at hrun
  · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hrun
    have hshort : ¬ 1024 < min count initial.stream.length := by
      have hcount : count ≤ 255 := by
        have h := hread
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
        omega
      omega
    by_cases hwidth : digest = [] ∨ 32 < digest.length
    · simp [hwidth] at hrun
    · simp [hwidth, hshort] at hrun
      rcases hrun with ⟨_, hstate⟩
      exact congrArg State.stream hstate.symm

theorem hashlockTemplate_accepts (primitives : Primitives)
    (input output : Register) (count : Nat) (digest : Bytes)
    (initial : State)
    (haccept : Accepts primitives
      (hashlockTemplate input output count digest) initial) :
    (primitives.sha256 initial.stream).take digest.length = digest := by
  obtain ⟨final, hrun, hstream, _, _⟩ := haccept
  have hhash := hashlockTemplate_sound primitives input output count digest initial final hrun
  have hdrop := hashlockTemplate_final_stream primitives input output count digest
    initial final hrun
  have hfull : initial.stream.take count = initial.stream := by
    have htail : initial.stream.drop count = [] := hdrop.symm.trans hstream
    simpa [htail] using (List.take_append_drop count initial.stream)
  simpa [hfull] using hhash

/-- The same theorem specializes to every four-byte (32-bit) hash value. -/
theorem hashlock32bit_sound (primitives : Primitives)
    (input output : Register) (count : Nat) (digest : Bytes)
    (hlen : digest.length = 4) (initial : State)
    (haccept : Accepts primitives
      (hashlockTemplate input output count digest) initial) :
    (primitives.sha256 initial.stream).take 4 = digest := by
  simpa [hlen] using
    (hashlockTemplate_accepts primitives input output count digest initial haccept)

/-- A key-hash template leaves the committed HASH160 value symbolic. The
input is supplied by the witness, not fixed when this theorem is checked. -/
def keyHashTemplate (key hashRegister : Register) (keyLength : Nat)
    (keyHash : Bytes) : List Instruction :=
  [.read key keyLength, .hash160 hashRegister key,
    .verifyLiteral hashRegister keyHash]

theorem keyHashTemplate_sound (primitives : Primitives)
    (key hashRegister : Register) (keyLength : Nat) (keyHash : Bytes)
    (initial final : State)
    (hrun : runProgram primitives
      (keyHashTemplate key hashRegister keyLength keyHash) initial = some final) :
    (primitives.hash160 (initial.stream.take keyLength)).take 20 = keyHash := by
  unfold keyHashTemplate at hrun
  simp only [runProgram, Instruction.run] at hrun
  by_cases hread : keyLength == 0 || keyLength > 255 ||
      keyLength > initial.stream.length
  · simp [hread] at hrun
  · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hrun
    have hshort : ¬ 520 < min keyLength initial.stream.length := by
      have hcount : keyLength ≤ 255 := by
        have h := hread
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
        omega
      omega
    simp [hshort] at hrun
    exact hrun.1

theorem keyHashTemplate_accepts (primitives : Primitives)
    (key hashRegister : Register) (keyLength : Nat) (keyHash : Bytes)
    (initial : State)
    (haccept : Accepts primitives
      (keyHashTemplate key hashRegister keyLength keyHash) initial) :
    (primitives.hash160 initial.stream).take 20 = keyHash := by
  obtain ⟨final, hrun, hstream, _, _⟩ := haccept
  have hhash := keyHashTemplate_sound primitives key hashRegister keyLength
    keyHash initial final hrun
  have hdrop : final.stream = initial.stream.drop keyLength := by
    unfold keyHashTemplate at hrun
    simp only [runProgram, Instruction.run] at hrun
    by_cases hread : keyLength == 0 || keyLength > 255 ||
        keyLength > initial.stream.length
    · simp [hread] at hrun
    · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hrun
      have hshort : ¬ 520 < min keyLength initial.stream.length := by
        have hcount : keyLength ≤ 255 := by
          have h := hread
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
          omega
        omega
      simp [hshort] at hrun
      rcases hrun with ⟨_, hstate⟩
      exact congrArg State.stream hstate.symm
  have htail : initial.stream.drop keyLength = [] := hdrop.symm.trans hstream
  have hfull : initial.stream.take keyLength = initial.stream := by
    simpa [htail] using (List.take_append_drop keyLength initial.stream)
  simpa [hfull] using hhash

/-- Fixed-register authorization pattern. The public key hash is a symbolic
template parameter; the key, signature, and transaction digest are supplied
at spend time. -/
def keyHashSignatureTemplate (keyHash : Bytes) : List Instruction :=
  [.loadCurve .secp256k1, .read 0 32, .read 1 64, .hash160 2 0,
    .verifyLiteral 2 keyHash, .sighash 3,
    .schnorr 4 0 1 3, .verify (.reg 4)]

theorem keyHashSignatureTemplate_sound (primitives : Primitives)
    (keyHash key signature message : Bytes)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (final : State)
    (hrun : runProgram primitives (keyHashSignatureTemplate keyHash)
      { stream := key ++ signature, transactionDigest := message } = some final) :
    (primitives.hash160 key).take 20 = keyHash ∧
      primitives.schnorrVerify .secp256k1 key signature message = true := by
  unfold keyHashSignatureTemplate at hrun
  simp [runProgram, Instruction.run, hkey, hsig] at hrun
  have hsigdropped : signature.drop 64 = [] := by simp [hsig]
  have hsigtake : signature.take 64 = signature := by
    simpa [hsigdropped] using (List.take_append_drop 64 signature)
  simp only [hsigtake] at hrun
  by_cases hhash : (primitives.hash160 key).take 20 = keyHash
  · by_cases hschnorr : primitives.schnorrVerify .secp256k1 key signature message = true
    · exact ⟨hhash, hschnorr⟩
    · simp [hhash, hschnorr, Source.value, scriptTruthy] at hrun
  · simp [hhash] at hrun

theorem keyHashSignatureTemplate_complete (primitives : Primitives)
    (keyHash key signature message : Bytes)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (hhash : (primitives.hash160 key).take 20 = keyHash)
    (hschnorr : primitives.schnorrVerify .secp256k1 key signature message = true) :
    Accepts primitives (keyHashSignatureTemplate keyHash)
      { stream := key ++ signature, transactionDigest := message } := by
  have hsigdropped : signature.drop 64 = [] := by simp [hsig]
  have hsigtake : signature.take 64 = signature := by
    simpa [hsigdropped] using (List.take_append_drop 64 signature)
  simp [Accepts, keyHashSignatureTemplate, runProgram, Instruction.run,
    hkey, hsig, hsigtake, hsigdropped, hhash, hschnorr,
    Source.value, scriptTruthy]

end RegScript
