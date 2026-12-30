import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderBatch
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall

set_option maxRecDepth 8192

structure Plan where
  first : Nat
  last : Nat
  batch : Nat
  result : Bool → Driver.Status

private def header : Expr → Bool
  | .load (.param "header" "unsigned int") => true
  | _ => false

/-- All three headers forward the original state and scan flag, beginning
with an empty record list. Only the batch header permits a continuation. -/
def decodeWith (visit : Stmt) : Stmt → Option Plan
  | .branch (.op "&&" "int"
      (.op ">=" "int" lo (.convert .integral "unsigned int" (.num first "int")))
      (.op "<=" "int" hi (.convert .integral "unsigned int" (.num last "int"))))
      (.ret (.call "Outcome"
        (.convert .function "Outcome (*)(Machine *, WalkState *, unsigned int, _Bool, _Bool)"
          (.fn "rs_batch_visit" "Outcome (Machine *, WalkState *, unsigned int, _Bool, _Bool)"))
        [m,s,h,flag,.convert .truth "_Bool" (.num 0 "int")])) .absent => do
    guard (machine m && state s && header lo && header hi && header h && scan flag)
    let .block [_,_,.declare [⟨"batch","_Bool",some (.convert .truth "_Bool"
          (.op "==" "int" which (.convert .integral "unsigned int" value))),none,false⟩],_,_,
        .doLoop (.block [_,_,_,_,_,_,_,_,_,.branch _ reply .absent,_]) _,_] := visit | none
    guard (header which)
    let (.hex batch "int") := value | none
    let (_,result) ← HeaderOutcome.decision reply
    return ⟨first,last,batch,result⟩
  | _ => none

end RegScript.CSource.HeaderBatch
