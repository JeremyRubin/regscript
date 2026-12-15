import RegScript.PhysicalLowering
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

def hash256 (host : Host) (ords : List Nat) (dst : Nat) :
    Action total (ReleaseMachine.hash256 true host ords dst) := by
  unfold ReleaseMachine.hash256
  normalizeOpcode
  opcodeSteps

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
