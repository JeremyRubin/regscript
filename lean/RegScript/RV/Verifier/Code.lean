import RegScript.RVLinked
import RegScript.RV.Verifier.Image

/-! The production link. The blocks are a proof and storage convenience.
All instruction addresses are relative to the same linked origin. -/
namespace RegScript.RV64.Verifier

def little (w : Nat) : List Nat :=
  [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216]

def words := blocks.flatten
def text := words.flatMap little
def code := loadLinked text 0

/-- No truncation. An oversized high byte will be rejected by the loader. -/
theorem load_word (w pc : Nat) (ws : List Nat) (fits : w < 2^32) :
    loadLinked ((w :: ws).flatMap little) pc =
      decodeLinked pc w :: loadLinked (ws.flatMap little) (pc+1) := by
  let a := w % 256
  let b := w / 256 % 256
  let c := w / 65536 % 256
  let d := w / 16777216
  change (if a < 256 && b < 256 && c < 256 && d < 256 then
      decodeLinked pc (a + b*256 + c*65536 + d*16777216)
    else .mk .illegal 0 0 0) :: _ = _
  have eq : a + b*256 + c*65536 + d*16777216 = w := by unfold a b c d; omega
  rw [if_pos, eq]
  · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold a b c d
  omega

theorem size (ws : List Nat) (pc : Nat) :
    (loadLinked (ws.flatMap little) pc).length = ws.length := by
  induction ws generalizing pc with
  | nil => rfl
  | cons w ws ih =>
    change (_ :: loadLinked (ws.flatMap little) (pc+1)).length = ws.length+1
    exact congrArg Nat.succ (ih (pc+1))

set_option maxRecDepth 16384 in
theorem word_count : words.length = 11669 := by
  rw [words, List.length_flatten]
  decide +kernel

theorem code_length : code.length = 11669 := (size words 0).trans word_count

theorem layout : rs_verify = origin ∧ dataAddress = address (code.length+1) ∧
    dataAddress + rodata.length ≤ memcpy ∧ free < 2^64 := by
  rw [code_length]
  decide +kernel

end RegScript.RV64.Verifier
