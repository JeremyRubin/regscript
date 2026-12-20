import RegScript.DequeOpTrees
import RegScript.CSource.Clang.Equality

namespace RegScript.CSource.DeclaredBankOps.Decode
open RestrictedC (BankOpProgram BankTag)

set_option maxRecDepth 8192

/- Extract the variable operands first. The final comparison checks all
remaining syntax, including repeated operands, casts, and short-circuit
order. An underscore here never permits an extra instruction. -/
private def literal : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 3:int" [] => some 3
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 8:int" [] => some 8
  | .node "IntegerLiteral 15:int" [] => some 15
  | .node "IntegerLiteral 16:int" [] => some 16
  | .node "IntegerLiteral 24:int" [] => some 24
  | .node "IntegerLiteral 32:int" [] => some 32
  | .node "IntegerLiteral 64:int" [] => some 64
  | .node "IntegerLiteral 128:int" [] => some 128
  | .node "IntegerLiteral 160:int" [] => some 160
  | .node "IntegerLiteral 192:int" [] => some 192
  | .node "IntegerLiteral 208:int" [] => some 208
  | .node "IntegerLiteral 240:int" [] => some 240
  | .node "IntegerLiteral 254:int" [] => some 254
  | .node "IntegerLiteral 255:int" [] => some 255
  | _ => none

private def tag : Tree → Option BankTag
  | .node "EnumConstantDecl READ:int" [] => some .read
  | .node "EnumConstantDecl WRITE:int" [] => some .write
  | .node "EnumConstantDecl PUSH:int" [] => some .push
  | .node "EnumConstantDecl POP:int" [] => some .pop
  | .node "EnumConstantDecl POPFRONT:int" [] => some .popFront
  | .node "EnumConstantDecl COUNT:int" [] => some .count
  | .node "EnumConstantDecl BWRITE:int" [] => some .bwrite
  | _ => none

private def countByte : Tree → Option (Option Nat)
  | .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "IntegerLiteral 0:int" []] => some none
  | .node "CStyleCastExpr IntegralCast:uint8_t" [.node "BinaryOperator >>:uint32_t" [_,s]] =>
    some <$> literal s
  | .node "CStyleCastExpr IntegralCast:uint8_t" [.node "ImplicitCastExpr LValueToRValue:uint32_t" [_]] =>
    some (some 0)
  | _ => none

private def countBytes : Tree → Option (List (Option Nat))
  | .node "CaseStmt" [_, .node "CompoundStmt" [_, .node "DeclStmt" [
      .node _ [.node _ bytes]], _]] => bytes.mapM countByte
  | _ => none

private def writeUnit : Tree → Option Nat
  | .node "CaseStmt" [_, .node "CaseStmt" [_, .node "CompoundStmt" [_,_,_,_,_,
      .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
        .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [_,
          .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [_,_,
            .node "CallExpr:size_t" [_,_,.node "ImplicitCastExpr IntegralCast:size_t" [n]]]]],_]]]]]] =>
    literal n
  | _ => none

private def operands (age op : Tree) : Option BankOpProgram := do
  let .node _ [_,_,_,_,.node "CompoundStmt" [first,_]] := age | none
  let .node "IfStmt" [.node "BinaryOperator <:int" [_,ordinal],_,esc] := first | none
  let .node "IfStmt" [.node "BinaryOperator ==:int" [_,escaped],_,cell] := esc | none
  let .node "IfStmt" [.node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [_,reg],_],
    .node "CompoundStmt" [_,_,_,.node "ForStmt" [_,_,.node "BinaryOperator <:int" [_,
      .node "ImplicitCastExpr IntegralCast:unsigned int" [width]],_,_]],
    .node "IfStmt" [_,_,forward]] := cell | none
  let .node "IfStmt" [.node "BinaryOperator <:int" [_,reverse],_,.node "IfStmt" [_,_,last]] :=
    forward | none
  let .node "IfStmt" [.node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [_,lo],
    .node "BinaryOperator <:int" [_,hi]],_,_] := last | none
  let .node _ [_,_,_,_,.node "CompoundStmt" [.node "DeclStmt" [.node "EnumDecl" tags],_,address,
    _,_,_,.node "SwitchStmt" [_,.node "CompoundStmt" [indexed,_,_,count,_]]]] := op | none
  let .node "IfStmt" [.node "BinaryOperator <:int" [_,
    .node "ImplicitCastExpr IntegralCast:unsigned int" [extended]],.node "CompoundStmt" [
      .node "BinaryOperator =:unsigned int" [_,.node "BinaryOperator >>:unsigned int" [_,shift]],
      .node "BinaryOperator =:unsigned int" [_,.node "BinaryOperator &:unsigned int" [_,
        .node "ImplicitCastExpr IntegralCast:unsigned int" [mask]]]],_] := address | none
  return ⟨← literal ordinal, ← literal reverse, ← literal reg, ← literal lo, ← literal hi,
    ← literal escaped, ← literal extended, ← literal shift, ← literal mask, ← literal width,
    ← writeUnit indexed, ← tags.mapM tag, ← countBytes count⟩

private def matchesTrees (age op : Tree) (p : BankOpProgram) :=
  age.same p.ageTree && (op.same (p.opTree false) || op.same (p.opTree true))

def read (age op : Tree) : Option BankOpProgram := do
  let p ← operands age op
  guard (matchesTrees age op p)
  return p

theorem sound {age op : Tree} {p : BankOpProgram} (ok : read age op = some p) :
    age = p.ageTree ∧ ∃ size32, op = p.opTree size32 := by
  unfold read at ok
  obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  by_cases eq : matchesTrees age op q = true
  · simp [guard, eq] at rest
    subst q
    simpa [matchesTrees, Bool.exists_bool] using eq
  · simp [guard, eq, failure] at rest

deriving instance DecidableEq for BankOpProgram

set_option maxHeartbeats 400000 in
/-- Both Clang spellings of sizeof(word) decode to the same program. -/
theorem round_trip (size32 : Bool) :
    read RestrictedC.bankOpProgram.ageTree (RestrictedC.bankOpProgram.opTree size32) =
      some RestrictedC.bankOpProgram := by
  let p := RestrictedC.bankOpProgram
  have parsed : operands p.ageTree (p.opTree size32) = some p := by
    cases size32 <;> decide +kernel
  change read p.ageTree (p.opTree size32) = some p
  unfold read
  rw [parsed]
  have eq : matchesTrees p.ageTree (p.opTree size32) p = true := by
    cases size32 <;> simp [matchesTrees]
  simp [guard,eq]

end RegScript.CSource.DeclaredBankOps.Decode
