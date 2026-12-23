import RegScript.CSource.Batch.Code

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
        .branch (.op cmp "int" (.convert .integral "unsigned int" (.load (.var "cursors" "uint8_t")))
          (.load (.arrow "max_cursors" "unsigned int" (.load (.var "d" "Deques *")))))
          (.eval (.op "=" "unsigned int" (.arrow "max_cursors" "unsigned int"
            (.load (.var "d" "Deques *"))) (.convert .integral "unsigned int" (.load (.var "cursors" "uint8_t"))))) .absent,
        .ret _]) .absent, _, _, _, _, _, _, _, _, _] =>
    match cmp with
    | ">" => some (fun high n => if n > high then n else high)
    | "<" => some (fun high n => if n < high then n else high)
    | _ => none
  | _ => none

def selected := (Dispatch.lookup "deque_batch").bind fun p => decode p.body

private def generated := (decode batchRules.frame.body).get (by rfl)

theorem round_trip : selected = some generated := by
  rw [selected,← (BatchCode.frame.iff importedFrame).mpr rfl]
  rfl

def update := selected.get (Option.isSome_of_eq_some round_trip)

theorem update_eq (high n : Nat) : update high n = max high n := by
  rw [show update = generated from Option.get_of_eq_some _ round_trip]
  change (if n > high then n else high) = _
  split <;> omega

end RegScript.CSource.BatchPeak
