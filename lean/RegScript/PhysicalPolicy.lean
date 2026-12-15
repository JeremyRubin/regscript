import RegScript.PhysicalLowering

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
  unfold ReleaseMachine.curve
  normalizeOpcode
  opcodeSteps

def signature (host : Host) (dst : Nat) (d : Domain) (pk sig msg : Bytes) :
    Action total (ReleaseMachine.signature true host dst d pk sig msg) := by
  rw [ReleaseMachine.signature_eq]
  unfold ReleaseMachine.signature ReleaseMachine.finishSignature
  simp only [Bool.false_eq_true,↓reduceIte]
  opcodeSteps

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
