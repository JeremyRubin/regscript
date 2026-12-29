import RegScript.ReleasePolicy
import RegScript.Nano.Symbolic.Truth
import RegScript.Nano.Curve.Signature

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage
open ReleaseMachine (Host)

def signature (dst : Nat) (d : VM.Domain) (pk sig msg : Value) : Handler :=
  let (width,cost) := VM.schnorrParams d
  ensure (pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32) <|
    charge cost fun args s =>
      writeTruth dst (CurveSignature.expression (CurveSignature.shape d)
        ((CurveSignature.raw d).map literal) pk sig msg) args s

def verifySignature (d : VM.Domain) (pk sig msg : Bytes) : Option Bool :=
  some (VM.Schnorr.verify Hash.sha256 d pk sig msg)

variable (env : BVExpr.Assignment) (host : Host) (real : host.schnorr = verifySignature)
include real

theorem signature_eq (dst : Nat) (d : VM.Domain) (pk sig msg : Value) :
    Correct env host.context (signature dst d pk sig msg)
      (ReleaseMachine.signature false host dst d
        (readValue env pk) (readValue env sig) (readValue env msg)) := by
  simp only [signature, ReleaseMachine.signature, ReleaseMachine.finishSignature,
    Bool.false_eq_true, ↓reduceIte, real, verifySignature, readValue, List.length_map]
  cases VM.schnorrParams d with
  | mk width cost =>
    apply ensure_eq
    intro _
    apply charge_eq
    simp only [show ∀ b : Bool, (liftM (some b) : ReleaseMachine.Op Bool) = pure b
      from fun _ => rfl, pure_bind]
    exact writeTruth_eq dst _ _ (CurveSignature.expression_eq d _ pk sig msg env (literal_eq env _))

def schnorr (os : List Nat) (dst : Nat) : Handler :=
  operand os fun pk => operand os fun sig => operand os fun msg =>
    fun args s => signature dst s.curve pk sig msg args s

theorem schnorr_eq (os : List Nat) (dst : Nat) :
    Correct env host.context (schnorr os dst)
      (ReleaseMachine.verifySchnorr false host os dst) := by
  simp only [schnorr, ReleaseMachine.verifySchnorr, ReleaseMachine.input,
    CSource.ReleaseEffects.operand_eq]
  refine operand_eq os fun pk => operand_eq os fun sig => operand_eq os fun msg => ?_
  intro args s t h
  simp only [h.curve]
  exact signature_eq env host real dst t.curve pk sig msg args s t h

end RegScript.NanoBase.Symbolic.Frame
