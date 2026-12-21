import RegScript.CSource.Public.Control
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Public
open PooledEntry
open RestrictedC.Verifier.Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def written (out : Option Receipt) (r : Receipt) := out.map fun _ => r

/-- The standalone entry passes its result pointer directly and
supplies neither a physical override nor a transaction balance. -/
theorem standalone_source (count : Nat) (out : Option Receipt) :
    run .standalone importedVerify ⟨count,0⟩ none out =
      .call ⟨count,0,none,if out.isSome then .result else .null,out⟩
        fun ok r => .done ⟨ok,none,written out r,false⟩ := by
  cases out <;> rfl

/-- A null balance cannot reach verify_input. The wrapper clears
the caller's result if present and resets the workspace error. -/
theorem missing_source (params : Parameters) (out : Option Receipt) :
    run .pooled importedPooled params none out =
      .done ⟨false,none,written out {},true⟩ := by
  cases out <;> rfl

/-- One call with a local receipt. The balance and output depend on
the success bit even for arbitrary contents of that temporary. -/
theorem pooled_source (params : Parameters) (ticks : UInt32) (out : Option Receipt) :
    run .pooled importedPooled params (some ticks) out =
      .call ⟨params.count,params.physical,some ticks,.receipt,written out {}⟩
        fun ok r => .done ⟨ok, some (if ok then r.remaining else 0),
          written out (if ok then r else {}), false⟩ := by
  cases out <;> apply congrArg (Execution.call _) <;> funext ok r <;> cases ok <;> try rfl
  all_goals
    conv => rhs; rw [← show r.remaining.toNat.toUInt32 = r.remaining by simp]
    rfl

/-- Executing either generated program's projected tree gives exactly
the requests and continuations of the corresponding imported C body.
This equality holds before choosing any callee implementation. -/
theorem round_trip (params : Parameters) (ticks : Option UInt32) (out : Option Receipt) :
    run .standalone (rsVerify.tree false) params none out =
      run .standalone importedVerify params none out ∧
    run .pooled (rsVerifyPooled.tree false) params ticks out =
      run .pooled importedPooled params ticks out := by
  rw [rs_verify_source, rs_verify_pooled_source]
  exact ⟨rfl,rfl⟩

end RegScript.CSource.Public
