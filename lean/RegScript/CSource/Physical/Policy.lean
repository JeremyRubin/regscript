import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Charge.PolicyHash
import RegScript.CSource.Memory.OperandSize
import RegScript.CSourceReleaseCurve

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)
open ReleaseWords

def site (host : Host) (ords : List Nat) (off : Nat) :
    Action total (ReleaseMachine.selectSite true host ords off) := by
  unfold ReleaseMachine.selectSite
  normalizeOpcode
  opcodeSteps

def curve (host : Host) : Action total (ReleaseMachine.curve true host) := by
  rw [←Curves.loadDeclared_eq]
  unfold Curves.loadDeclared
  simp only [ReleaseReaders.codeByte_eq,ReleaseReaders.compactCode_eq,ReleaseReaders.takeCode_eq]
  opcodeSteps

private def finishSignature (dst cost : Nat) (verdict : Unit → Option Bool) :
    Action total (ReleaseMachine.finishSignature dst cost verdict) := by
  unfold ReleaseMachine.finishSignature
  opcodeSteps

def signature (host : Host) (dst : Nat) (d : Domain) (pk sig msg : Bytes) :
    Action total (ReleaseMachine.signature true host dst d pk sig msg) := by
  let provider : Curves.Provider := ⟨fun _ => false,fun _ key sig msg => host.schnorr d key sig msg⟩
  refine ⟨fun m => Curves.schnorrInputs provider (Curves.curveArg d) pk sig msg
    (fun cost verdict => (finishSignature dst cost verdict).run m),fun m => ?_⟩
  exact Curves.schnorrInputs_map provider _ pk sig msg _ _ _ fun cost verdict =>
    (finishSignature dst cost verdict).correct m

def schnorr (host : Host) (ords : List Nat) (dst : Nat) :
    Action total (ReleaseMachine.verifySchnorr true host ords dst) := by
  unfold ReleaseMachine.verifySchnorr
  normalizeOpcode
  repeat' first | exact signature _ _ _ _ _ _ | opcodeStep

def bytesOp (ords : List Nat) (dst : Nat) (kind : CPolicyBytes.Kind) :
    Action total (ReleaseMachine.bytesOp true ords dst kind) := by
  unfold ReleaseMachine.bytesOp
  normalizeOpcode
  opcodeSteps

private def finishHash (host : Host) (dst : Nat) (a : Bytes) (cost : PolicyExec.Hash.Charge) :
    Action total (do
      ReleaseMachine.debit cost.ticks
      let bytes ← liftM (PolicyExec.Hash.hash256 host.context a)
      ReleaseMachine.hashCount cost.calls cost.blocks
      ReleaseMachine.write dst bytes) := by
  opcodeSteps

def hash256 (host : Host) (ords : List Nat) (dst : Nat) :
    Action total (ReleaseMachine.hash256 true host ords dst) := by
  let read := operand (total := total) ords.head?
  let finish (a : Bytes) := (finishHash (total := total) host dst a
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
    Action total (ReleaseMachine.runArm true host ords op dst a) := by
  cases a <;> unfold ReleaseMachine.runArm <;> try normalizeOpcode
  all_goals repeat' first
    | exact schnorr _ _ _
    | exact bytesOp _ _ _
    | exact hash256 _ _ _
    | exact curve _
    | opcodeStep

def policy (host : Host) (ords : List Nat) (offset dst : Nat) :
    Action total (ReleaseMachine.sourcePolicy host ords offset dst) := by
  unfold ReleaseMachine.sourcePolicy
  normalizeOpcode
  repeat' first | exact site _ _ _ | exact policyArm _ _ _ _ _ | opcodeStep

end RegScript.CSource.Physical
