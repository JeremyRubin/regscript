import SailImages
import RegScript.RV.Verifier.Code

/-! Link the individual word proofs to the executable verifier byte list.
Blocks split elaboration work only. Each instruction uses its absolute
index in the original text, including branches crossing block boundaries. -/
namespace RegScript.RV64.SailProof

open Verifier

def WordsChecked : Nat → List Nat → Prop
  | _, [] => True
  | pc, w :: ws =>
    w < 2^32 ∧ Agrees pc (decodeLinked pc w) w ∧ WordsChecked (pc+1) ws

def BlocksChecked : Nat → List (List Nat) → Prop
  | _, [] => True
  | pc, block :: rest =>
    WordsChecked pc block ∧ BlocksChecked (pc+block.length) rest

/-- A replayed block must have the same starting PC and the same
words. Decoding agreement alone can reduce to the same proposition
at different PCs, for example on position-independent code. -/
theorem WordsChecked.reuse {pc next : Nat} {ws other : List Nat}
    (proof : WordsChecked pc ws) (position : pc = next) (bytes : ws = other) :
    WordsChecked next other := by
  subst next other
  exact proof

private theorem joinWords {pc : Nat} {xs ys : List Nat}
    (left : WordsChecked pc xs) (right : WordsChecked (pc+xs.length) ys) :
    WordsChecked pc (xs ++ ys) := by
  induction xs generalizing pc with
  | nil => exact right
  | cons w ws ih =>
    rw [List.length_cons, show pc + (ws.length+1) = pc+1+ws.length by omega] at right
    exact ⟨left.1, left.2.1, ih left.2.2 right⟩

theorem BlocksChecked.flatten {pc : Nat} {bs : List (List Nat)}
    (ok : BlocksChecked pc bs) : WordsChecked pc bs.flatten := by
  induction bs generalizing pc with
  | nil => trivial
  | cons block bs ih => exact joinWords ok.1 (ih ok.2)

theorem WordsChecked.lookup {pc n : Nat} {ws : List Nat} {i : Insn}
    (ok : WordsChecked pc ws) (atPC : (loadLinked (ws.flatMap little) pc)[n]? = some i) :
    ∃ w, wordAt (ws.flatMap little) n = some w ∧ Agrees (pc+n) i w := by
  induction ws generalizing pc n with
  | nil => change ([] : List Insn)[n]? = some i at atPC; simp at atPC
  | cons w ws ih =>
    rw [load_word w pc ws ok.1] at atPC
    cases n with
    | zero =>
      obtain rfl := Option.some.inj atPC
      refine ⟨w, ?_, ok.2.1⟩
      change some (w % 256 + w / 256 % 256 * 256 + w / 65536 % 256 * 65536 +
        w / 16777216 * 16777216) = some w
      congr 1
      omega
    | succ n =>
      rw [show pc + (n+1) = pc+1+n by omega]
      exact ih ok.2.2 atPC

end RegScript.RV64.SailProof
