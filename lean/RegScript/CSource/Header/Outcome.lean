import RegScript.Verifier.IR
import RegScript.WalkControl

namespace RegScript.CSource.HeaderOutcome
open RestrictedC.Verifier (Expr Stmt)

def status : Expr → Option Driver.Status
  | .enumVal "COMPLETE" => some .complete
  | .enumVal "INVALID" => some .invalid
  | .enumVal "SUCCESS_MARKER" => some .marker
  | .enumVal "WALK_MORE" => some .more
  | _ => none

/-- A failed guard returns INVALID immediately. -/
def reject : Stmt → Option Expr
  | .branch e (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent => some e
  | _ => none

/-- Keep both outcomes of the conditional return, including the one
selected when a helper fails or its call is short-circuited. -/
def decision : Stmt → Option (Expr × (Bool → Driver.Status))
  | .ret (.convert .integral "Outcome" (.cond "int" test hit miss)) => do
    let onTrue ← status hit
    let onFalse ← status miss
    return (test,fun ok => if ok then onTrue else onFalse)
  | _ => none

end RegScript.CSource.HeaderOutcome
