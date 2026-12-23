import RegScript.CSource.Batch.Code

namespace RegScript.CSource.BatchPeak
open RestrictedC.Verifier RestrictedC.Verifier.Batch

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private def rejects : Stmt → Bool
  | .ret (.convert .truth "_Bool" .no)
  | .ret (.convert .truth "_Bool" (.num 0 "int")) => true
  | _ => false

/-- The directory accumulates the cursor count across banks. Recover the
guard and update together, requiring both to use the same Deques field. -/
def decode : Stmt → Option (Nat → Nat → Option Nat)
  | .block [
      .declare [⟨"d","Deques *",some (.load (.arrow "deques" "Deques *"
        (.load (.param "m" "Machine *")))),none,false⟩], _, _, _, _, _, _, _,
      .forLoop _ _ _ (.block (_ :: _ :: _ :: _ ::
        .branch (.op ">" "int" (.load (.var "cursors" "unsigned int"))
          (.op "-" "unsigned int" (.convert .integral "unsigned int" (.num limit "int"))
            (.load (.arrow "cursor_count" "unsigned int" (.load (.var "d" "Deques *"))))))
          reject .absent :: _ ::
        .eval (.update op "unsigned int" "unsigned int"
          (.arrow "cursor_count" "unsigned int" (.load (.var "d" "Deques *")))
          (.load (.var "cursors" "unsigned int"))) :: _)), _, _] =>
    if !rejects reject then none else match op with
    | "+=" => some (fun count n => if n > limit - count then none else some (count + n))
    | "-=" => some (fun count n => if n > limit - count then none else some ((count + 2^32 - n) % 2^32))
    | _ => none
  | _ => none

def selected := (Dispatch.lookup "deque_layout").bind fun p => decode p.body

private def generated := (decode directory.layout.body).get (by rfl)

theorem round_trip : selected = some generated := by
  rw [selected,← (BatchCode.layout.iff importedLayout).mpr rfl]
  rfl

def update := selected.get (Option.isSome_of_eq_some round_trip)

theorem update_eq (count n : Nat) (valid : count ≤ 255) :
    update count n = if count + n ≤ 255 then some (count + n) else none := by
  rw [show update = generated from Option.get_of_eq_some _ round_trip]
  change (if n > 255 - count then none else some (count + n)) = _
  split <;> split <;> first | rfl | omega

end RegScript.CSource.BatchPeak
