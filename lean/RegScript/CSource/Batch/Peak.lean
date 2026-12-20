import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.Batch

namespace RegScript.CSource.BatchPeak
open RestrictedC.Verifier RestrictedC.Verifier.Batch

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- Read the comparison and the conditional store from the scan
branch of deque_batch. Both accesses must use the same Deques field.
The complete statement tree is checked on import. -/
def decode : Stmt → Option (Nat → Nat → Nat)
  | .block [
      .declare [⟨"d","Deques *",some (.load (.arrow "deques" "Deques *"
        (.load (.param "m" "Machine *")))),none,false⟩], _, _, _, _, _,
      .branch (.load (.param "scan" "_Bool")) (.block [_,_,_,
        .branch (.op cmp "int" (.load (.var "cursors" "uint32_t"))
          (.load (.arrow "max_cursors" "unsigned int" (.load (.var "d" "Deques *")))))
          (.eval (.op "=" "unsigned int" (.arrow "max_cursors" "unsigned int"
            (.load (.var "d" "Deques *"))) (.load (.var "cursors" "uint32_t")))) .absent,
        .ret _]) .absent, _, _, _, _, _, _, _, _, _] =>
    match cmp with
    | ">" => some (fun high n => if n > high then n else high)
    | "<" => some (fun high n => if n < high then n else high)
    | _ => none
  | _ => none

private def imported : Clang.Imported := (cPrograms! "verify.c" ["deque_batch"])[0]

def update := (decode imported.program.body).get (by rfl)

theorem round_trip :
    imported.source = importedFrame ∧
    imported.program.tree false = batchRules.frame.tree false ∧
    decode batchRules.frame.body = some update := by
  exact ⟨rfl,rfl,rfl⟩

theorem update_eq (high n : Nat) : update high n = max high n := by
  change (if n > high then n else high) = _
  split <;> omega

end RegScript.CSource.BatchPeak
