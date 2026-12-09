import RegScript.HostLeaf
import RegScript.NativeExecuteCorrect

namespace RegScript.Native
open Host

/-- The return value and the two work counters visible through rs_verify.
The three profiling counters have no counterpart in the transaction result. -/
structure Receipt where
  accepted : Bool
  spent : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def Receipt.ofLeaf (budget : Nat) : Option VM.Result → Receipt
  | none => ⟨false, 0, 0⟩
  | some .marker => ⟨true, 0, budget⟩
  | some (.normal remaining) => ⟨true, budget - remaining, remaining⟩

structure Envelope where
  stream : Bytes
  program : Bytes
  siblings : Bytes
  payload : Option Bytes
  deriving DecidableEq, Repr

def Envelope.items (e : Envelope) : List Bytes := leafWitness e.program e.stream e.siblings e.payload

theorem Envelope.program_le_size (e : Envelope) : e.program.length ≤ witnessSize e.items := by
  rcases e with ⟨s,p,path,_ | ann⟩ <;> simp [Envelope.items,leafWitness,witnessSize] <;> omega

/-- C item order and exact control and annex tags. The control path length,
witness funding and authentication are checked after decoding these spans. -/
def envelope : List Bytes → Option Envelope
  | [s, p, 0xe9 :: path] => some ⟨s, p, path, none⟩
  | [s, p, 0xe9 :: path, 0x50 :: ann] => some ⟨s, p, path, some ann⟩
  | _ => none

theorem envelope_items (e : Envelope) : envelope e.items = some e := by
  rcases e with ⟨s, p, path, _ | ann⟩ <;> rfl

theorem envelope_eq_some {witness : List Bytes} {e : Envelope} :
    envelope witness = some e ↔ witness = e.items := by
  constructor
  · unfold envelope
    split <;> simp only [Option.some.injEq, reduceCtorEq]
    all_goals first | rintro rfl; rfl | exact False.elim
  · rintro rfl
    exact envelope_items e

/-- Witness admission shared by both native evaluators. -/
def admitEnvelope (auth : Envelope → Option VM.Context) (witness : List Bytes) :
    Option (Envelope × VM.Context) := do
  guard (witnessSize witness ≤ 4000000)
  let e ← envelope witness
  guard (e.siblings.length % 32 = 0 ∧ e.siblings.length ≤ 4096)
  return (e, ← auth e)

/-- Work receipt for the absolute-cursor evaluator and its bound host context. -/
def verifyEnvelope (auth : Envelope → Option VM.Context) (witness : List Bytes) : Receipt :=
  let budget := 571 + witnessSize witness
  .ofLeaf budget (do
    let (e, ctx) ← admitEnvelope auth witness
    Execute.evalLeaf ctx e.program e.stream budget)

/-- The concrete host callback checks the commitment and installs the leaf
and annex into the signature-hash context. -/
def authenticate (tx : Tx) (idx : UInt32) (e : Envelope) : Option VM.Context := do
  let input ← tx.inputs[idx.toNat]?
  guard (input.spent.script = [0x52, 0x20] ++
    merkleRoot Hash.sha256 e.siblings (leafHash Hash.sha256 e.program))
  return leafContext tx input idx e.program e.payload

/-- Compare C-style input checks with transaction validation on any tagged
envelope, including missing inputs, depth zero and incorrect commitments. -/
theorem verifyEnvelope_items_eq (tx : Tx) (idx : UInt32) (e : Envelope) :
    verifyEnvelope (authenticate tx idx) e.items =
      Receipt.ofLeaf (571 + witnessSize e.items) (Host.checkInput tx idx e.items) := by
  have native_eq (cap : witnessSize e.items ≤ 4000000) (ctx : VM.Context) (stream : Bytes) (budget : Nat) :
      Execute.evalLeaf ctx e.program stream budget = VM.evalLeaf ctx e.program stream budget :=
    Execute.evalLeaf_eq _ _ _ _ (Nat.le_trans e.program_le_size cap)
  rcases e with ⟨s, p, path, payload⟩
  simp only [verifyEnvelope, admitEnvelope, envelope_items]
  cases hi : tx.inputs[idx.toNat]? with
  | none =>
    cases payload <;> simp [authenticate, Host.checkInput, validate, prepare, hi, guard,
      Envelope.items, leafWitness]
    all_goals split <;> simp [failure]
  | some input =>
    have root := Host.merkleRoot_leaf_length path p
    by_cases matched : input.spent.script =
        0x52 :: 0x20 :: merkleRoot Hash.sha256 path (leafHash Hash.sha256 p)
    all_goals cases payload <;> simp [Envelope.items, leafWitness] at native_eq <;>
      simp [authenticate, Host.checkInput, validate, prepare, hi, guard, Envelope.items,
        leafWitness, root, crypto, matched, leafContext]
    case' pos.none | neg.none =>
      by_cases funded : witnessSize [s, p, 0xe9 :: path] ≤ 4000000
    case' pos.some ann | neg.some ann =>
      by_cases funded : witnessSize [s, p, 0xe9 :: path, 0x50 :: ann] ≤ 4000000
    all_goals
      by_cases depth : path.length % 32 = 0 ∧ path.length ≤ 4096 <;>
        simp [funded, depth, failure, native_eq] <;> rfl

private theorem items_of_leaf (tx : Tx) (idx : UInt32) (witness : List Bytes)
    (ctx : VM.Context) (p s : Bytes) (n : Nat)
    (h : prepare crypto tx idx witness = some ⟨ctx, p, s, n⟩) :
    ∃ path payload, witness = leafWitness p s path payload := by
  unfold prepare at h
  cases hi : tx.inputs[idx.toNat]? <;> simp only [hi, bind, Option.bind_none, Option.bind_some] at h
  case none => contradiction
  by_cases cap : witnessSize witness ≤ 4000000 <;> simp only [guard, cap, if_true, if_false, pure,
    failure, Alternative.failure, Option.bind_none, Option.bind_some] at h
  case neg => contradiction
  cases hr : witness.reverse with
  | nil => simp [hr] at h
  | cons last rest =>
    simp only [hr] at h
    have back := congrArg List.reverse hr
    simp only [List.reverse_reverse, List.reverse_cons] at back
    by_cases ann : last.head? = some 0x50
    case' pos =>
      obtain ⟨payload, rfl⟩ := List.head?_eq_some_iff.mp ann
      simp only [ann, beq_self_eq_true, ↓reduceIte] at h
    case' neg =>
      simp only [beq_iff_eq, ann, ↓reduceIte] at h
    all_goals
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try (cases h; done)
      cases h
    · obtain ⟨path, he⟩ : ∃ path, last :: rest = [0xe9 :: path, p, s] := ⟨_, by assumption⟩
      rw [he] at hr
      exact ⟨path, none, by simpa [leafWitness] using congrArg List.reverse hr⟩
    · exact ⟨_, some _, back⟩

/-- Every list of witness items, including malformed lists. This compares the
native interface contract against the public transaction validator. -/
theorem verifyEnvelope_eq (tx : Tx) (idx : UInt32) (witness : List Bytes) :
    verifyEnvelope (authenticate tx idx) witness =
      Receipt.ofLeaf (571 + witnessSize witness) (Host.checkInput tx idx witness) := by
  cases decoded : envelope witness with
  | some e =>
    rw [envelope_eq_some.mp decoded]
    exact verifyEnvelope_items_eq tx idx e
  | none =>
    have reject : verifyEnvelope (authenticate tx idx) witness = Receipt.ofLeaf (571 + witnessSize witness) none := by
      by_cases cap : witnessSize witness ≤ 4000000 <;>
        simp [verifyEnvelope, admitEnvelope, cap, decoded, guard, failure]
    rw [reject]
    unfold Host.checkInput validate
    cases h : prepare crypto tx idx witness with
    | none => rfl
    | some entry =>
      obtain ⟨ctx, p, s, n⟩ := entry
      obtain ⟨path, payload, hw⟩ := items_of_leaf tx idx witness ctx p s n h
      have good := (envelope_eq_some (e := ⟨s, p, path, payload⟩)).mpr hw
      rw [decoded] at good
      contradiction

/-- Equality of the public acceptance bits for every witness, including
single-leaf spends whose path contains no siblings. -/
theorem verifyEnvelope_accepts (tx : Tx) (idx : UInt32) (witness : List Bytes) :
    (verifyEnvelope (authenticate tx idx) witness).accepted = (Host.checkInput tx idx witness).isSome := by
  rw [verifyEnvelope_eq]
  cases Host.checkInput tx idx witness with
  | none => rfl
  | some result => cases result <;> rfl

theorem Envelope.min_witness_size (e : Envelope) : 5 ≤ witnessSize e.items := by
  have prefixSize (n : Nat) : 1 ≤ (compact n).length := by
    simp [compact, apply_ite List.length, Host.le] <;> grind
  rcases e with ⟨s, p, path, _ | ann⟩ <;>
    simp [Envelope.items, leafWitness, witnessSize] <;> grind

/-- A register input contributes at least 164 base weight units in addition
to its serialized witness. Other block contents only reduce this ceiling. -/
theorem block_funded_work_le (inputs : List Envelope)
    (weight : (inputs.map (fun e => 164 + witnessSize e.items)).sum ≤ 4000000) :
    (inputs.map (fun e => 571 + witnessSize e.items)).sum ≤ 13632876 := by
  let inputWeight (e : Envelope) := 164 + witnessSize e.items
  let funded (e : Envelope) := 571 + witnessSize e.items
  have totals : 169 * inputs.length ≤ (inputs.map inputWeight).sum ∧
      (inputs.map funded).sum = (inputs.map inputWeight).sum + 407 * inputs.length := by
    clear weight
    induction inputs with
    | nil => decide
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, inputWeight, funded]
      have := e.min_witness_size
      dsimp only [inputWeight, funded] at ih
      omega
  change (inputs.map inputWeight).sum ≤ 4000000 at weight
  change (inputs.map funded).sum ≤ 13632876
  omega

end RegScript.Native
