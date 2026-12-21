import RegScript.CSourceTree
import RegScript.CSource.Clang.Tags

namespace RegScript.CSource.Tree

/-- Read a nonnegative decimal literal from a Clang tag. Check the
complete spelling after accumulating digits, including the C type.
The list operations reduce in the kernel. -/
def literal (ty : String) (t : Tree) : Option Nat := do
  let .node tag [] := t | none
  let digits := ((Clang.tagChars tag).drop "IntegerLiteral ".length).takeWhile Char.isDigit
  let n := digits.foldl (fun x c => 10*x + (c.toNat - '0'.toNat)) 0
  guard (tag == s!"IntegerLiteral {n}:{ty}")
  return n

theorem literal_sound {ty : String} {t : Tree} {n : Nat} (ok : literal ty t = some n) :
    t = .node s!"IntegerLiteral {n}:{ty}" [] := by
  obtain ⟨tag,args⟩ := t
  cases args with
  | cons => contradiction
  | nil =>
    simp only [literal,guard] at ok
    split at ok
    · rename_i h
      cases ok
      exact congrArg (fun name => node name []) (eq_of_beq h)
    · contradiction

/-- The colon after the decimal digits is a delimiter even when the
type spelling starts with a digit. -/
theorem literal_complete (ty : String) (n : Nat) :
    literal ty (.node s!"IntegerLiteral {n}:{ty}" []) = some n := by
  have digits : ((Clang.tagChars s!"IntegerLiteral {n}:{ty}").drop
      "IntegerLiteral ".length).takeWhile Char.isDigit = Nat.toDigits 10 n := by
    rw [Clang.tagChars_eq, String.append_assoc, String.append_assoc]
    change ((("IntegerLiteral " ++ (toString n ++ (":" ++ ty))).toList).drop
      "IntegerLiteral ".length).takeWhile Char.isDigit = _
    rw [String.toList_append, ← String.length_toList, List.drop_left,
      String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.takeWhile_append_of_pos (fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)]
    rw [String.toList_append]
    change Nat.toDigits 10 n ++ [] = _
    exact List.append_nil _
  simp only [literal, digits, ← Nat.ofDigitChars_eq_foldl, Nat.ofDigitChars_ten_toDigits]
  simp [guard]

end RegScript.CSource.Tree
