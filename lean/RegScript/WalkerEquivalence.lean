import RegScript.Concrete
import RegScript.WalkerCorrect

namespace RegScript.Walker
open VM

/-- Validate and execute the wire bytes without building an instruction tree. -/
def evalLeaf (ctx : Context) (program stream : Bytes) (budget : Nat) : Option VM.Result :=
  match Wire.preflight program with
  | .malformed => none
  | .marker => some .marker
  | .complete =>
    (run Wire.decodeFrame (step ctx program) [.range program.length 0 [] program]
      { stream, work := budget }).bind finish

/-- The byte walker and the tree evaluator are equal as functions, including
malformed programs, success markers, rejection and remaining work. -/
theorem evalLeaf_eq : evalLeaf = VM.evalLeaf := by
  funext ctx program stream budget
  unfold evalLeaf VM.evalLeaf
  rw [Wire.preflight_eq]
  cases parsed : Wire.scan program with
  | malformed | success => rfl
  | program code =>
    simp only [Wire.PreflightResult.ofScan]
    rw [run_range_eq ctx program code parsed program.length 0 0 0 program code parsed]
    have done : run Wire.decodeFrame (step ctx program) [] = some := by
      funext st
      rw [run]
    rw [done, Option.bind_fun_some]

/-- Run the byte walker with the transaction context prepared by the host. -/
def validate (crypto : Host.Crypto) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) :
    Option Host.Result := do
  match ← Host.prepare crypto tx idx witness with
  | .depthZero => return .depthZero
  | .leaf ctx program stream budget => return .register (← evalLeaf ctx program stream budget)

theorem validate_eq : validate = Host.validate := by
  funext crypto tx idx witness
  unfold validate Host.validate
  rw [evalLeaf_eq]
  cases Host.prepare crypto tx idx witness with
  | none => rfl
  | some entry => cases entry <;> rfl

def checkInput := validate Host.crypto

/-- Equality at the public input boundary for every transaction, input index
and witness, with the concrete hash and signature algorithms. -/
theorem checkInput_eq : checkInput = Host.checkInput :=
  congrFun validate_eq Host.crypto

end RegScript.Walker
