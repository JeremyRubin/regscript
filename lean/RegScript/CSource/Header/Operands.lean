import RegScript.Verifier.IR

namespace RegScript.CSource.HeaderOperand
open RestrictedC.Verifier (Expr Stmt)

/-- These literals are nonnegative signed ints before the promotions
inserted by Clang. A promoted header byte has no sign bit set. -/
def number : Expr → Option Nat
  | .num n "int" => if n < 2^31 then some n else none
  | _ => none

def parts : Stmt → Option (Nat × Nat)
  | .declare [⟨"op","unsigned int",some (.convert .integral "unsigned int"
        (.op ">>" "int" (.convert .integral "int" (.load (.param "header" "uint8_t"))) bits)),none,false⟩,
      ⟨"dst","unsigned int",some (.convert .integral "unsigned int"
        (.op "&" "int" (.convert .integral "int" (.load (.param "header" "uint8_t"))) mask)),none,false⟩] => do
    let shift ← number bits
    guard (shift < 32)
    return (shift,← number mask)
  | _ => none

structure Inputs where
  header : Nat
  op : Nat
  dst : Nat
  repeatOp : Nat

/-- The first marker test precedes every per-opcode operand read.
Preserve the grouping of the imported comparisons and Boolean tests. -/
def marker : Expr → Option (Inputs → Bool)
  | .op "||" "int" x y => do
    let a ← marker x
    let b ← marker y
    return fun s => a s || b s
  | .op "&&" "int" x y => do
    let a ← marker x
    let b ← marker y
    return fun s => a s && b s
  | .op "==" "int" (.load (.var "op" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal "OP_REPEAT")) =>
    some fun s => s.op == s.repeatOp
  | .op "==" "int" (.load (.var "op" "unsigned int")) (.convert .integral "unsigned int" n) => do
    let val ← number n
    return fun s => s.op == val
  | .op "==" "int" (.convert .integral "int" (.load (.param "header" "uint8_t"))) n => do
    let val ← number n
    return fun s => s.header == val
  | .load (.var "dst" "unsigned int") => some fun s => s.dst != 0
  | _ => none

end RegScript.CSource.HeaderOperand
