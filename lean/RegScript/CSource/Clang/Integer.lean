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

end RegScript.CSource.Tree
