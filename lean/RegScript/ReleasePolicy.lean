import RegScript.ReleaseSliceExecution
import RegScript.CSource.Header.Execution
import RegScript.CSource.Site.Cache
import RegScript.CSourceReleaseEffects
import RegScript.ReleaseProduct
import RegScript.CSource.Policy.Conversions
import RegScript.CSource.Dispatch.Policy
import RegScript.CSourceValueOperations
import RegScript.CSourceTimelockValue
import RegScript.CSourceCurves
import RegScript.CSource.Hash.PolicyValue

namespace RegScript.ReleaseMachine
open VM CSource

/-- Named and explicit curves may have different callback implementations. -/
structure Host where
  context : VM.Context
  /-- The complete decoded leaf, shared by main and all callees. -/
  program : Bytes
  domain : Nat → Bytes → Bool := VM.validDomain
  schnorr : VM.Domain → Bytes → Bytes → Bytes → Option Bool

def input (fromC : Bool) (ords : List Nat) := ReleaseEffects.operand fromC ords.head?

def curve (fromC : Bool) (host : Host) : Op Unit := do
  let w := (← (ReleaseEffects.choose fromC none).codeByte).toNat
  if w = 0 then
    let id := (← ReleaseEffects.compactCode fromC).toNat
    if h : id < 2 then setCurve (.named ⟨id,h⟩) else failure
  else
    guard (w ≤ 66)
    let fields ← ReleaseEffects.takeCode fromC (6*w)
    guard (fields.head? != some 0)
    debit (units (1+6*w) + 4*(units w)^2)
    guard (host.domain w fields)
    setCurve (.explicit w fields)

def finishSignature (dst cost : Nat) (verdict : Unit → Option Bool) : Op Unit := do
  debit cost
  write dst (ReleaseWords.predicate (← liftM (verdict ())))

def signature (fromC : Bool) (host : Host) (dst : Nat) (d : Domain) (pk sig msg : Bytes) : Op Unit :=
  if fromC then fun s =>
    let provider : Curves.Provider :=
      ⟨fun _ => false, fun _ key signature message => host.schnorr d key signature message⟩
    Curves.schnorrInputs provider (Curves.curveArg d) pk sig msg
      (fun cost verdict => finishSignature dst cost verdict s)
  else do
    let (width, cost) := schnorrParams d
    guard (pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32)
    finishSignature dst cost (fun _ => host.schnorr d pk sig msg)

theorem signature_eq (host : Host) (dst : Nat) (d : Domain) (pk sig msg : Bytes) :
    signature true host dst d pk sig msg = signature false host dst d pk sig msg := by
  funext s
  unfold signature
  simp only [↓reduceIte, Bool.false_eq_true, Curves.schnorrInputs_eq]
  rcases shape : schnorrParams d with ⟨w, cost⟩
  by_cases ok : pk.length = w ∧ sig.length = 2*w ∧ msg.length = 32 <;>
    simp [guard, ok, failure, StateT.bind, pure, bind] <;> rfl

def verifySchnorr (fromC : Bool) (host : Host) (ords : List Nat) (dst : Nat) : Op Unit := do
  let pk ← input fromC ords
  let sig ← input fromC ords
  let msg ← input fromC ords
  signature fromC host dst (← getCurve) pk sig msg

def hashCount (calls nBlocks : Nat) : Op Unit := modify fun s =>
  {s with hashCalls := s.hashCalls + calls, hashBlocks := s.hashBlocks + nBlocks}

private def byteKind : UInt8 → Option CPolicyBytes.Kind
  | 0x25 => some .xor | 0x26 => some .and | 0x27 => some .or
  | 0x28 => some .invert | 0x29 => some .reverse | _ => none

private def boundKind : UInt8 → Option ReleaseBoundary.Op
  | 0x2a => some .load32 | 0x2b => some .loadCompact | 0x2c => some .packCompact
  | 0x2d => some .unpack | 0x2e => some .pack | _ => none

private theorem bound_code (op : UInt8) (k : ReleaseBoundary.Op) (h : boundKind op = some k) :
    k.code = op := by
  unfold boundKind at h
  split at h <;> cases h <;> rfl

def bytesOp (fromC : Bool) (ords : List Nat) (dst : Nat) (k : CPolicyBytes.Kind) : Op Unit := do
  let a ← input fromC ords
  if (if fromC then decide (k.code ≤ ByteValues.limit) else k.binary) then
    let b ← input fromC ords
    debit (if fromC then ByteValues.cost (a.length + b.length) else units (a.length + b.length))
    (ReleaseEffects.choose fromC ords.head?).write dst (if fromC then ByteValues.output k.code (max a.length b.length) a b else k.output a b)
  else
    debit (if fromC then ByteValues.cost a.length else units a.length)
    (ReleaseEffects.choose fromC ords.head?).write dst (if fromC then ByteValues.output k.code a.length a [] else k.output a [])

theorem bytesOp_eq (ords : List Nat) (dst : Nat) (k : CPolicyBytes.Kind) :
    bytesOp true ords dst k = bytesOp false ords dst k := by
  by_cases binary : k.binary = true
  · have eq (a b : Bytes) := ByteValues.byte_eq k a b (by simp [binary])
    simp [bytesOp, input, ByteValues.binary_eq, ByteValues.cost_eq, binary, eq]
  · have eq (a : Bytes) := ByteValues.byte_eq k a [] (by simp)
    simp [bytesOp, input, ByteValues.binary_eq, ByteValues.cost_eq, binary] <;> simp_all

/-- The declared leaf disables the three legacy hash codes in its scanner.
Only HASH256 reaches the policy hash arm in this release. -/
def hash256 (fromC : Bool) (host : Host) (ords : List Nat) (dst : Nat) : Op Unit := do
  let a ← input fromC ords
  let work := if fromC then PolicyExec.Hash.meter a.length
    else ⟨policyHashWork 0x0e a.length,2,blocks a.length + 1⟩
  debit work.ticks
  let bytes ← liftM (if fromC then PolicyExec.Hash.hash256 host.context a else hashValue host.context 0x0e a)
  hashCount work.calls work.blocks
  (ReleaseEffects.choose fromC ords.head?).write dst bytes

private def lockMode : UInt8 → Option CTimelock.Mode
  | 0x11 => some .height | 0x12 => some .blocks | 0x1c => some .time
  | 0x1d => some .intervals | _ => none

def runArm (fromC : Bool) (host : Host) (ords : List Nat) (op : UInt8) (dst : Nat) :
    ReleaseRoute.Arm → Op Unit
  | .arithmetic =>
    if fromC then ReleaseArithmetic.execute (ReleaseEffects.choose fromC ords.head?) op dst
    else ReleaseWords.arithmetic (ReleaseEffects.choose fromC ords.head?) op dst
  | .boundary => do
    let k ← liftM (boundKind op)
    if fromC then ReleaseBoundary.execute (ReleaseEffects.choose fromC ords.head?) k dst
    else ReleaseWords.boundary (ReleaseEffects.choose fromC ords.head?) op dst
  | .byteop => do bytesOp fromC ords dst (← liftM (byteKind op))
  | .literal => do
    let inline := if fromC then ReleaseRoute.Test.constant.matchesKind op else op == 0x00
    let n := (← if inline then ReleaseEffects.compactCode fromC else (ReleaseEffects.choose fromC ords.head?).compactStream).toNat
    guard (n ≤ 520)
    debit (units n)
    (ReleaseEffects.choose fromC ords.head?).write dst (← if inline then ReleaseEffects.takeCode fromC n else (ReleaseEffects.choose fromC ords.head?).takeStream n)
  | .size => do
    let io := ReleaseEffects.choose fromC ords.head?
    let sel ← io.codeByte
    let n ← if sel = 0x0f then pure host.program.length else do
      pure (← io.source sel).length
    io.write dst (ReleaseWords.word n)
  | .move => do
    let a ← input fromC ords
    debit (units a.length)
    (ReleaseEffects.choose fromC ords.head?).write dst a
  -- Declared headers intercept these as markers. A direct call into
  -- the policy switch with nonnull deques also cannot succeed.
  | .depth | .stackAt | .toAlt | .fromAlt => failure
  | .equal => do
    let a ← input fromC ords
    let b ← input fromC ords
    debit (units (max a.length b.length))
    (ReleaseEffects.choose fromC ords.head?).write dst (ReleaseWords.predicate (a == b))
  | .binaryTruth => do
    let a ← input fromC ords
    let b ← input fromC ords
    debit (units (a.length+b.length))
    let truth := if fromC then TruthValue.packed else ReleaseWords.truth
    let both := if fromC then ReleaseRoute.Test.conjunction.matchesKind op else op == 0x08
    (ReleaseEffects.choose fromC ords.head?).write dst (ReleaseWords.predicate (if both then truth a && truth b else truth a || truth b))
  | .unaryTruth => do
    let a ← input fromC ords
    debit (units a.length)
    let b := if fromC then TruthValue.packed a else ReleaseWords.truth a
    let verify := if fromC then ReleaseRoute.Test.verify.matchesKind op else op == 0x13
    if verify then guard b else
      let negate := if fromC then ReleaseRoute.Test.negate.matchesKind op else op == 0x0a
      (ReleaseEffects.choose fromC ords.head?).write dst (ReleaseWords.predicate (if negate then !b else b))
  | .timelock => do
    let a ← input fromC ords
    let mode ← liftM (lockMode op)
    if fromC then liftM (PolicyExec.Timelock.evaluate mode host.context a)
    else liftM (VM.timelock host.context mode.op a)
  | .reserved => do let _ ← (ReleaseEffects.choose fromC ords.head?).codeByte; pure ()
  | .hash => do guard (op = 0x0e); hash256 fromC host ords dst
  | .loadCurve => curve fromC host
  | .schnorr => verifySchnorr fromC host ords dst
  | .reject => failure

def policy (host : Host) (ords : List Nat) (_offset dst : Nat) : Op Unit := do
  let op ← codeByte
  if let some form := ReleaseSliceFields.policyForm op then
    return ← slice false host.program form ords.head? dst
  if ReleaseProduct.handles op then
    return ← ReleaseProduct.execute (effects ords.head?) op dst
  runArm false host ords op dst (ReleaseRoute.wireArm op)

/-- Same concrete state, using the imported switch, C arithmetic and
boundary handlers, and the source-linked byte and truth loops. -/
def sourcePolicy (host : Host) (ords : List Nat) (_offset dst : Nat) : Op Unit := do
  let op ← (ReleaseEffects.words ords.head?).codeByte
  if let some form := ReleaseSliceFields.policyForm op then
    return ← slice true host.program form ords.head? dst
  if ReleaseProduct.handles op then
    return ← ReleaseProduct.source (ReleaseEffects.words ords.head?) op dst
  HeaderProgram.policyCall op dst
    (fun kind dest => runArm true host ords kind dest (ReleaseRoute.route kind))

theorem runArm_eq (host : Host) (ords : List Nat) (op : UInt8) (dst : Nat) (a : ReleaseRoute.Arm) :
    runArm true host ords op dst a = runArm false host ords op dst a := by
  have tr : TruthValue.packed = ReleaseWords.truth := funext TruthValue.packed_eq
  cases a <;> simp [runArm, ReleaseRoute.Test.matches_eq, ReleaseRoute.Test.wire,
    input, curve, ReleaseArithmetic.execute_eq, ReleaseBoundary.execute_eq, bytesOp_eq,
    PolicyExec.Timelock.evaluate_eq, tr, hash256, PolicyExec.Hash.meter_eq, PolicyExec.Hash.hash256_eq,
    verifySchnorr, signature_eq]
  cases h : boundKind op with
  | none => rfl
  | some k =>
    have liftSome : (liftM (some k) : Op ReleaseBoundary.Op) = pure k := rfl
    simp only [liftSome, pure_bind, bound_code op k h]

theorem sourcePolicy_eq (host : Host) (ords : List Nat) (offset dst : Nat) :
    sourcePolicy host ords offset dst = policy host ords offset dst := by
  simp [sourcePolicy, ReleaseProduct.source_eq, slice_eq, HeaderProgram.policyCall_eq, policy, ReleaseEffects.words_eq,
    effects, ReleaseRoute.route_eq, runArm_eq]

end RegScript.ReleaseMachine
