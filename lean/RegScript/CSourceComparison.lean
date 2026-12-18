import RegScript.CSourceFrontend

/-! Comparisons in the unsigned reader and page table. Clang supplies
the operands and operators. Each user must also prove that rendering
the whole program reproduces Clang's declaration, so the token scan
alone cannot authorize a change to the surrounding C statements. -/
namespace RegScript.CSource

inductive Comparison where
  | lt | le | gt | ge | eq | ne
  deriving Lean.ToExpr

def Comparison.symbol : Comparison → String
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "=="
  | .ne => "!="

def Comparison.test (op : Comparison) (x y : Nat) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)

/-- Collect candidates from Clang's space-separated output. The exact
rendering check also validates types, literal suffixes and grouping. -/
def scalarFields (body : String) : List Nat × List Comparison :=
  let words := body.splitOn " "
  let ops : List Comparison := [.lt, .le, .gt, .ge, .eq, .ne]
  (words.filterMap fun w => (w.takeWhile Char.isDigit).toNat?,
   words.filterMap fun w => ops.find? (fun op => op.symbol == w))

end RegScript.CSource
