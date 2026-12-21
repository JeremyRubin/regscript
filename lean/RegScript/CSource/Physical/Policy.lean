import RegScript.CSource.Hash.PolicyBuffers
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Forward
import RegScript.CSource.Charge.PolicyHash
import RegScript.CSource.Memory.OperandSize
import RegScript.CSourceReleaseCurve

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)
open ReleaseWords

def site (p : SignatureSite.Plan) (ord : Option Nat) (size : Nat) (walk : Unit → Option Nat) :
    Action ctx (SignatureSite.execute p ord size walk) := by
  unfold SignatureSite.execute SignatureSite.finish SignatureSite.scalar
  normalizeOpcode
  opcodeSteps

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

def bytesOp (ords : List Nat) (dst : Nat) (kind : CPolicyBytes.Kind) :
    Action ctx (ReleaseMachine.bytesOp true ords dst kind) := by
  unfold ReleaseMachine.bytesOp
  normalizeOpcode
  opcodeSteps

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
  let read := operand (ctx := ctx) ords.head?
  let finish (a : Bytes) := (finishHash (ctx := ctx) host dst a
    (PolicyExec.Hash.wordMeter .word64 a.length)).run
  refine ⟨read.run >>= finish, ?_⟩
  intro m
  unfold ReleaseMachine.hash256 ReleaseMachine.input
  rw [ReleaseEffects.operand_eq]
  change ((read.run m).bind (fun p => finish p.1 p.2)).map _ =
    ((ReleaseWords.operand (ReleaseMachine.effects ords.head?) (view m)).bind _)
  rw [← read.correct m]
  cases got : read.run m with
  | none => rfl
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have room := operand_size (m := m) (ord := ords.head?) (v := a) (t := t) got
    unfold finish
    simp only [Option.bind_some, Option.map_some, ReleaseEffects.choose_eq, ↓reduceIte]
    rw [PolicyExec.Hash.wordMeter_eq _ _ room]
    exact (finishHash host dst a (PolicyExec.Hash.meter a.length)).correct t

def policyArm (host : Host) (ords : List Nat) (op : UInt8) (dst : Nat) (a : ReleaseRoute.Arm) :
    Action ctx (ReleaseMachine.runArm true host ords op dst a) := by
  cases a <;> unfold ReleaseMachine.runArm <;> try normalizeOpcode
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

def policy (host : Host) (ords : List Nat) (offset dst : Nat) :
    Action ctx (ReleaseMachine.sourcePolicy host ords offset dst) := by
  unfold ReleaseMachine.sourcePolicy HeaderProgram.policyCall ReleaseMachine.sourceSite
  normalizeOpcode
  repeat' first | exact site _ _ _ _ | exact policyArm _ _ _ _ _ | opcodeStep

end RegScript.CSource.Physical
