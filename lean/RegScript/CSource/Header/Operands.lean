import RegScript.Verifier.IR
import RegScript.CSource.Clang.Declarations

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

/-- The early dispatch and the following marker test use the same header
and opcode. Preserve the grouping of their imported comparisons. -/
def test : Expr → Option (Inputs → Bool)
  | .op "||" "int" x y => do
    let a ← test x
    let b ← test y
    return fun s => a s || b s
  | .op "&&" "int" x y => do
    let a ← test x
    let b ← test y
    return fun s => a s && b s
  | .op "==" "int" (.load (.var "op" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal "OP_REPEAT")) =>
    some fun s => s.op == s.repeatOp
  | .op "==" "int" (.load (.var "op" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal "OP_HASH")) =>
    some fun s => s.op == (cEnumValue! "OP_HASH")
  | .op "==" "int" (.load (.var "op" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal "OP_JOIN")) =>
    some fun s => s.op == (cEnumValue! "OP_JOIN")
  | .op "==" "int" (.load (.var "op" "unsigned int")) (.convert .integral "unsigned int" n) => do
    let val ← number n
    return fun s => s.op == val
  | .op "==" "int" (.convert .integral "int" (.load (.param "header" "uint8_t"))) n => do
    let val ← number n
    return fun s => s.header == val
  | .load (.var "dst" "unsigned int") => some fun s => s.dst != 0
  | _ => none

end RegScript.CSource.HeaderOperand
