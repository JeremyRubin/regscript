import RegScript.CSource.Physical.Slice
import RegScript.CSource.Hash.PolicyBuffers
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Forward
import RegScript.CSource.Charge.PolicyHash
import RegScript.CSource.Physical.Pair
import RegScript.CSource.Policy.Work
import RegScript.CSourceReleaseCurve

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)
open ReleaseWords

private def installCurve (c : StoredCurve) :
    Action ctx (ReleaseMachine.setCurve (CurveLoad.installed c.arg)) :=
  ⟨fun m => some ((),{m with curve := c}),fun _ => rfl⟩

private def namedCurve (id : Fin 2) :
    Action ctx (ReleaseMachine.setCurve (.named id)) := by
  rw [← StoredCurve.named_domain id]
  exact installCurve (.named id)

private def explicitCurve (width : UInt8) (fields : Bytes) :
    Action ctx (ReleaseMachine.setCurve (.explicit width.toNat fields)) := by
  rw [← StoredCurve.explicit_domain width fields]
  exact installCurve (.explicit width fields)

def curve (host : Host) : Action ctx (ReleaseMachine.curve true host) := by
  rw [←Curves.loadDeclared_eq]
  unfold Curves.loadDeclared
  simp only [ReleaseReaders.codeByte_eq,ReleaseReaders.compactCode_eq,ReleaseReaders.takeCode_eq]
  repeat' first | exact namedCurve _ | exact explicitCurve _ _ | opcodeStep

private def finishSignature (dst cost : Nat) (verdict : Unit → Option Bool) :
    Action ctx (ReleaseMachine.finishSignature dst cost verdict) := by
  unfold ReleaseMachine.finishSignature
  opcodeSteps

/-- SCHNORR reads the same stored argument for operand lengths, work
and the callback, including the width and the borrowed descriptor. -/
def signature (host : Host) (dst : Nat) (pk sig msg : Bytes) :
    Action ctx (do
      let d ← ReleaseMachine.getCurve
      ReleaseMachine.signature true host dst d pk sig msg) := by
  refine ⟨fun m => Curves.schnorrInputs (Curves.services host) m.curve.arg pk sig msg
    (fun cost verdict => (finishSignature dst cost verdict).run m),fun m => ?_⟩
  change _ = ReleaseMachine.signature true host dst (CurveLoad.installed m.curve.arg)
    pk sig msg (view m)
  refine (Curves.schnorrInputs_map (Curves.services host) m.curve.arg pk sig msg _
    (fun cost verdict => ReleaseMachine.finishSignature dst cost verdict (view m)) _ fun cost verdict =>
      (finishSignature dst cost verdict).correct m).trans ?_
  simp only [ReleaseMachine.signature, ↓reduceIte, m.curve.canonical, Curves.schnorrInputs,
    Curves.services_schnorr]

def schnorr (host : Host) (ords : List Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.verifySchnorr true host ords dst) := by
  unfold ReleaseMachine.verifySchnorr
  normalizeOpcode
  repeat' first | exact signature _ _ _ _ _ | opcodeStep

/-- Only a successful physical read provides a length to the fee code. -/
private def withBounded {op : ReleaseMachine.Op Bytes} (reader : Action ctx op)
    (size : Bounded reader) {k : Bytes → ReleaseMachine.Op Unit}
    (next : ∀ a : Bytes, a.length ≤ 520 → Action ctx (k a)) :
    Action ctx (op >>= k) where
  run m := match got : reader.run m with
    | none => none
    | some (a,t) => (next a (size got)).run t
  correct m := by
    change _ = ((op (view m)).bind fun p => k p.1 p.2)
    rw [← reader.correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i a t got
      conv => rhs; rw [got]
      exact (next a (size got)).correct t

private def withOperand (ord : Option Nat) {k : Bytes → ReleaseMachine.Op Unit}
    (next : ∀ a : Bytes, a.length ≤ 520 → Action ctx (k a)) :
    Action ctx (ReleaseWords.operand (ReleaseMachine.effects ord) >>= k) :=
  withBounded (operand ord) (fun h => operand_size h) next

private theorem selected_size (ord : Option Nat) (sel : UInt8) :
    Bounded (ctx := ctx) (source ord sel) := by
  intro m t v read
  have same := (source ord sel).correct m
  rw [read,Option.map_some] at same
  exact source_value_size _ same.symm

private def byteDebit {a b : Nat} (ha : a ≤ 520) (hb : b ≤ 520) :
    Action ctx (ReleaseMachine.debit (ByteValues.cost (a+b))) := by
  rw [← (PolicyWork.byte_price .word64 ha hb).2.1]
  exact debit _

def bytesOp (ords : List Nat) (dst : Nat) (kind : CPolicyBytes.Kind) :
    Action ctx (ReleaseMachine.bytesOp true ords dst kind) := by
  unfold ReleaseMachine.bytesOp
  normalizeOpcode
  by_cases binary : kind.code ≤ ByteValues.limit
  · simp only [binary,decide_true,↓reduceIte]
    apply withPair ords.head?
    intro a b ha hb
    exact bindAction (byteDebit ha hb) fun _ => write _ _
  · simp only [binary,decide_false,Bool.false_eq_true,↓reduceIte]
    apply withOperand
    intro a ha
    exact bindAction (byteDebit ha (Nat.zero_le 520)) fun _ => write _ _

private def finishHash (host : Host) (dst : Nat) (a : Bytes) (cost : PolicyExec.Hash.Charge) :
    Action ctx (do
      ReleaseMachine.debit cost.ticks
      let bytes ← liftM (PolicyExec.Hash.hash256 host.context a)
      ReleaseMachine.hashCount cost.calls cost.blocks
      ReleaseMachine.write dst bytes) := by
  apply bindAction (debit _); intro _
  rw [← PolicyDigest.execute_eq]
  apply bindAction (liftAction _); intro bytes
  change Action ctx (do
    ReleaseMachine.hashCount cost.calls 0
    ReleaseMachine.hashCount 0 cost.blocks
    ReleaseMachine.write dst bytes)
  opcodeSteps

def hash256 (host : Host) (ords : List Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.hash256 true host ords dst) := by
  unfold ReleaseMachine.hash256
  normalizeOpcode
  apply withOperand
  intro a room
  rw [← PolicyExec.Hash.wordMeter_eq .word64 a.length room]
  exact finishHash host dst a (PolicyExec.Hash.wordMeter .word64 a.length)

private def writeBool (ord : Option Nat) (dst : Nat) (v : Bool) :
    Action ctx (ReleaseMachine.write dst (ReleaseWords.predicate v)) where
  run := ReleaseArithmetic.putBool (words ord) dst v
  correct := by rw [ReleaseArithmetic.putBool_eq]; exact (write dst _).correct

private def writeSize (ord : Option Nat) (dst n : Nat) (room : n ≤ 520) :
    Action ctx (ReleaseMachine.write dst (word n)) where
  run := ReleaseArithmetic.put (words ord) dst (PolicyInline.size n)
  correct := by
    rw [ReleaseArithmetic.put_eq,PolicyInline.size_eq room]
    exact (write dst _).correct

/-- An unsupported expression or an unsafe read would yield none.
The equation ties the executable result to the next logical effect. -/
private def evaluated {α : Type} {x : α} {k : α → ReleaseMachine.Op Unit}
    (result : Option α) (ok : result = some x) (next : ∀ y, Action ctx (k y)) :
    Action ctx (k x) where
  run m := result.bind fun y => (next y).run m
  correct m := by rw [ok]; exact (next x).correct m

private def finishTest (dst : Nat) : PolicyInline.Result → ReleaseMachine.Op Unit
  | .verify ok => guard ok
  | .write v => ReleaseMachine.write dst (ReleaseWords.predicate v)

private def test (ord : Option Nat) (op : UInt8) (dst : Nat) (a : Bytes) :
    Action ctx (if ReleaseRoute.Test.verify.matchesKind op then guard (TruthValue.packed a)
      else ReleaseMachine.write dst (ReleaseWords.predicate (if ReleaseRoute.Test.negate.matchesKind op
        then !(TruthValue.packed a) else TruthValue.packed a))) := by
  have action := evaluated (ctx := ctx) (k := finishTest dst)
    (PolicyInline.test op a) (PolicyInline.test_eq op a) fun
      | .verify _ => guardAction _
      | .write v => writeBool ord dst v
  split <;> rename_i h <;> simp only [h,↓reduceIte] at action <;> exact action

private def literal (n : Nat) {k : ReleaseMachine.Op Unit} (next : Action ctx k) :
    Action ctx (do
      guard (n ≤ 520)
      ReleaseMachine.debit (units n)
      k) := by
  by_cases room : n ≤ 520
  · rw [← PolicyInline.literal_fee .word64 room]
    exact bindAction (guardAction _) fun _ => bindAction (debit _) fun _ => next
  · refine ⟨failure, fun m => ?_⟩
    simp [guard,room,StateT.bind,bind,failure]
    rfl

def policyArm (host : Host) (ords : List Nat) (op : UInt8) (dst : Nat) (a : ReleaseRoute.Arm) :
    Action ctx (ReleaseMachine.runArm true host ords op dst a) := by
  cases a <;> unfold ReleaseMachine.runArm <;> try normalizeOpcode
  case literal =>
    split
    · apply bindAction compactCode
      intro n
      apply literal n.toNat
      opcodeSteps
    · apply bindAction compactStream
      intro n
      apply literal n.toNat
      opcodeSteps
  case size =>
    apply bindAction codeByte
    intro sel
    have tag : (15 : UInt8) = PolicyInline.sizeFields.1.toUInt8 := rfl
    rw [tag]
    split
    · refine ⟨ReleaseArithmetic.put (words ords.head?) dst (PolicyInline.size host.program.length), ?_⟩
      rw [ReleaseArithmetic.put_eq]
      rw [show PolicyInline.size = Nat.toUInt64 from rfl,ReleaseArithmetic.word_mod]
      exact (write dst _).correct
    · apply withBounded (source ords.head? sel) (selected_size _ _)
      intro a room
      exact writeSize ords.head? dst a.length room
  case equal =>
    apply withPair ords.head?
    intro a b ha hb
    rw [← PolicyInline.equal_fee .word64 ha hb]
    apply bindAction (debit _); intro _
    exact evaluated (k := fun v => ReleaseMachine.write dst (ReleaseWords.predicate v))
      (PolicyInline.compareBytes a b) (PolicyInline.compare_eq a b) (writeBool ords.head? dst)
  case binaryTruth =>
    apply withPair ords.head?
    intro a b ha hb
    rw [← PolicyInline.binary_fee .word64 ha hb]
    apply bindAction (debit _); intro _
    exact evaluated (k := fun v => ReleaseMachine.write dst (ReleaseWords.predicate v))
      (PolicyInline.combine op a b) (PolicyInline.combine_eq op a b) (writeBool ords.head? dst)
  case unaryTruth =>
    apply withOperand
    intro a ha
    rw [← PolicyInline.unary_fee .word64 ha]
    exact bindAction (debit _) fun _ => test ords.head? op dst a
  case move => exact move ords.head? dst
  case schnorr => exact schnorr host ords dst
  case loadCurve => exact curve host
  case byteop =>
    apply bindAction (liftAction _)
    exact bytesOp ords dst
  case hash =>
    apply bindAction (guardAction _)
    exact fun _ => hash256 host ords dst
  all_goals opcodeSteps

def product (ord : Option Nat) (kind : UInt8) (dst : Nat) :
    Action ctx (ReleaseProduct.source (ReleaseMachine.effects ord) kind dst) := by
  simp only [ReleaseProduct.source,ReleaseProduct.put,ReleaseArithmetic.read_eq,ReleaseArithmetic.put_eq]
  normalizeOpcode
  opcodeSteps

def policy (host : Host) (ords : List Nat) (offset dst : Nat) :
    Action ctx (ReleaseMachine.sourcePolicy host ords offset dst) := by
  unfold ReleaseMachine.sourcePolicy HeaderProgram.policyCall
  normalizeOpcode
  repeat' first | exact slice _ _ _ _ | exact product _ _ _ | exact policyArm _ _ _ _ _ | opcodeStep

end RegScript.CSource.Physical
