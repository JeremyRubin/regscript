import RegScript.NativeProgram
import RegScript.NativeReceipt

namespace RegScript.Native.Resident
open Host VM

/-- Register verifier for the resident fragment. Every returned
receipt includes the acceptance bit and both work counters. Outer none
means that an admitted script calls an unsupported resident handler. -/
def checkEnvelope (auth : Envelope → Option Context) (witness : List Bytes)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (slots : Fin 7 → Bytes) : Option Receipt :=
  let budget := workBudget (witnessSize witness)
  match admitEnvelope auth witness with
  | none => some (Receipt.ofLeaf budget none)
  | some (e, ctx) =>
    (checkWire ctx e.program (initial e.stream (UInt32.ofNat budget) lengthAt order payload slots)).map
      (Receipt.ofLeaf budget)

theorem checkEnvelope_eq (auth : Envelope → Option Context) (witness : List Bytes)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (slots : Fin 7 → Bytes) {receipt : Receipt}
    (checked : checkEnvelope auth witness lengthAt order payload slots = some receipt) :
    receipt = verifyEnvelope auth witness := by
  unfold verifyEnvelope
  cases input : admitEnvelope auth witness with
  | none =>
    simp [checkEnvelope, input] at checked
    exact checked.symm
  | some pair =>
    rcases pair with ⟨e, ctx⟩
    have cap : witnessSize witness ≤ 4000000 := by
      by_cases cap : witnessSize witness ≤ 4000000
      · exact cap
      · simp [admitEnvelope, guard, cap, failure] at input
    have parsed : envelope witness = some e := by
      cases env : envelope witness with
      | none => simp [admitEnvelope, cap, env, guard] at input
      | some other =>
        by_cases path : other.siblings.length % 32 = 0 ∧ other.siblings.length ≤ 4096
        · cases host : auth other <;> simp [admitEnvelope, cap, env, path, host, guard] at input
          rw [input.1]
        · simp [admitEnvelope, cap, env, path, guard, failure] at input
    have progCap : e.program.length ≤ 4000000 := Nat.le_trans e.program_le_size ((envelope_eq_some.mp parsed) ▸ cap)
    let b := workBudget (witnessSize witness)
    have fit : (UInt32.ofNat b).toNat = b := UInt32.toNat_ofNat_of_lt' (by change b < 4294967296; dsimp [b, workBudget]; omega)
    simp only [checkEnvelope, input] at checked
    cases ran : checkWire ctx e.program (initial e.stream (UInt32.ofNat b) lengthAt order payload slots) with
    | none => rw [show workBudget (witnessSize witness) = b from rfl, ran] at checked; contradiction
    | some res =>
      rw [show workBudget (witnessSize witness) = b from rfl, ran] at checked
      obtain rfl := Option.some.inj checked
      have agree := checkWire_eq e.program e.stream (UInt32.ofNat b) lengthAt order payload slots ran
      rw [fit] at agree
      simp [bind, Execute.evalLeaf_eq _ _ _ _ progCap, agree, b]

/-- Transfer each definitive resident receipt to the transaction-facing
contract with the same authenticated witness and signing context. -/
theorem checkInput_eq (tx : Tx) (idx : UInt32) (witness : List Bytes) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (slots : Fin 7 → Bytes) {receipt : Receipt}
    (checked : checkEnvelope (authenticate tx idx) witness lengthAt order payload slots = some receipt) :
    receipt = Receipt.ofLeaf (workBudget (witnessSize witness)) (Host.checkInput tx idx witness) :=
  (checkEnvelope_eq _ _ _ _ _ _ checked).trans (verifyEnvelope_eq ..)

/-- The receipt is definitive whenever the admitted, decoded
program uses resident handlers. Admission failures, malformed programs and
success markers require no handler proof. -/
theorem checkInput_of_eligible (tx : Tx) (idx : UInt32) (witness : List Bytes)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (slots : Fin 7 → Bytes)
    (eligible : ∀ e ctx code, admitEnvelope (authenticate tx idx) witness = some (e, ctx) →
      Wire.scan e.program = .program code → (compileCode code).isSome) :
    checkEnvelope (authenticate tx idx) witness lengthAt order payload slots =
      some (Receipt.ofLeaf (workBudget (witnessSize witness)) (Host.checkInput tx idx witness)) := by
  have total : (checkEnvelope (authenticate tx idx) witness lengthAt order payload slots).isSome := by
    unfold checkEnvelope
    cases admitted : admitEnvelope (authenticate tx idx) witness with
    | none => rfl
    | some pair =>
      obtain ⟨e, ctx⟩ := pair
      dsimp only
      cases parsed : Wire.scan e.program with
      | malformed | success => simp [checkWire, parsed]
      | program code =>
        rw [checkWire_program _ _ _ _ _ _ _ parsed (eligible e ctx code admitted parsed)]
        rfl
  cases checked : checkEnvelope (authenticate tx idx) witness lengthAt order payload slots with
  | none => simp [checked] at total
  | some receipt => exact congrArg some (checkInput_eq _ _ _ _ _ _ _ checked)

end RegScript.Native.Resident
