import RegScript.FourHCanonical
import RegScript.FourHNativeCopy

/-! The directory built before the native symbol scatter. On success its
pairs are the canonical start code and flat symbol offset for each width. -/
namespace RegScript.FourHNative
open FourHCanonical

private def layoutBody (test : String) :=
  "bool code_layout(const std::array<unsigned int, MAX_WIDTH + 1> &count, std::array<unsigned int, MAX_WIDTH + 1> &next, std::array<unsigned int, MAX_WIDTH + 1> &offsets) {\n    unsigned int first = 0, total = 0;\n    for (unsigned int n = 1; n <= MAX_WIDTH; ++n) {\n        next[n] = first;\n        offsets[n] = total;\n        if (first + count[n] " ++ test ++ " (1U << n))\n            return false;\n        first = (first + count[n]) * 2;\n        total += count[n];\n    }\n    return first == (1U << (MAX_WIDTH + 1));\n}"

/-- Interpret the guarded comparison in the imported Clang loop. The other
assignments and the completeness test belong to this fixed loop grammar. -/
private def importLayoutTest (file : String) : IO Bool := do
  let body ← cppDeclaration "code_layout" file
  if body = layoutBody ">" then return false
  if body = layoutBody ">=" then return true
  throw <| IO.userError "unsupported 4h code_layout"

elab "fourHLayoutRejectsFull!" : term => do
  let inclusive ← importLayoutTest (← Lean.getFileName)
  return Lean.mkConst (if inclusive then ``Bool.true else ``Bool.false)

private def layout (inclusive : Bool) (first total room : Nat) : List Nat → Option (List (Nat × Nat))
  | [] => if first = room then some [] else none
  | count :: tail => do
    if (if inclusive then first+count ≥ room else first+count > room) then none else
      return (first,total) :: (← layout inclusive ((first+count)*2) (total+count) (room*2) tail)

def firstCodes (first total : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | count :: tail => (first,total) :: firstCodes ((first+count)*2) (total+count) tail

private theorem layout_iff (ns : List Nat) (f t r : Nat) :
    layout false f t r ns = some (firstCodes f t ns) ↔ fits f r ns := by
  induction ns generalizing f t r with
  | nil => simp [layout, firstCodes, fits]
  | cons n ns ih =>
    by_cases over : f+n > r
    · simp [layout, over, fits]; omega
    · simp only [layout, Bool.false_eq_true, if_false, over, fits, firstCodes]
      have bound : f+n ≤ r := by omega
      rw [and_iff_right bound, Nat.mul_comm 2 (f+n), Nat.mul_comm 2 r, ← ih (t := t+n)]
      cases layout false ((f+n)*2) (t+n) (r*2) ns <;> simp

/-- A rejected native table cannot publish a different directory. -/
private theorem canonical_output (ns : List Nat) (f t r : Nat) (pairs : List (Nat × Nat)) :
    layout false f t r ns = some pairs → pairs = firstCodes f t ns := by
  induction ns generalizing f t r pairs with
  | nil => simp [layout, firstCodes]
  | cons n ns ih =>
    simp only [layout, Bool.false_eq_true, if_false]
    split
    · simp
    · cases h : layout false ((f+n)*2) (t+n) (r*2) ns with
      | none => simp
      | some tail =>
        intro ok
        simp [← Option.some.inj ok, firstCodes, ih _ _ _ _ h]

/-- Arrays are zero-initialized by the caller. Only indices 1 through the
maximum width are subsequently read. A rejected layout is discarded. -/
def codeLayout (ns : List Nat) := layout fourHLayoutRejectsFull! 0 0 2 ns

theorem codeLayout_eq (ns : List Nat) (pairs : List (Nat × Nat)) :
    codeLayout ns = some pairs ↔ occupied ns = 2^ns.length ∧ pairs = firstCodes 0 0 ns := by
  unfold codeLayout
  constructor
  · intro h
    have eq := canonical_output ns _ _ _ _ h
    subst pairs
    exact ⟨(complete_iff ..).mp ((layout_iff ..).mp h), rfl⟩
  · rintro ⟨h,rfl⟩
    exact (layout_iff ..).mpr ((complete_iff ..).mpr h)

/-- No unsigned intermediate overflows for any admitted width and a table
of at most 400 symbols. An oversubscribed row also has a safe sum to test. -/
theorem layout_word_bounds {width first count total : Nat} (w : width ≤ 15)
    (f : first ≤ 2^width) (c : count ≤ 400) (t : total ≤ 400) :
    first+count < 2^32 ∧ (first+count)*2 < 2^32 ∧ total+count < 2^32 ∧
    2^(width+1) < 2^32 := by
  have a : 2^width ≤ 2^15 := Nat.pow_le_pow_right (by decide) w
  rw [Nat.pow_succ]
  omega

end RegScript.FourHNative
