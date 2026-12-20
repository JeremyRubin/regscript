import RegScript.CSource.Header.Base
import RegScript.CSource.Header.Calls

namespace RegScript.CSource.BaseScan
open DirectoryLoop (reader)
open HeaderOperand (byte)
open RestrictedC.Verifier.Walk (importedSkipVector)

set_option maxRecDepth 8192

def byteRead (name : String) : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [call] =>
    HeaderOperand.readCall reader "rs_byte" "uint8_t" name call
  | _ => false

/-- Both scanners discard the payload. Check the null output pointer
and recover the original length expression before promotion. -/
def skipLength : Tree → Option Tree
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
      r,.node "ImplicitCastExpr IntegralCast:size_t" [n],
      .node "ImplicitCastExpr NullToPointer:RsSpan *" [.node "CStyleCastExpr NullToPointer:void *"
        [.node "IntegerLiteral 0:int" []]]]] => do
    guard (reader r)
    return n
  | _ => none

private def operation (t : Tree) : Option VectorOp := do
  if byteRead "count" t then return .readCount
  let n ← skipLength t
  if byte "count" n then return .skipCount
  let .node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "DeclRefExpr ParmVarDecl prefix:unsigned int" []] := n | none
  return .skipPrefix

def decodeVector : Tree → Option (List VectorOp)
  | .node "FunctionDecl static skip_vector:_Bool (Reader *, unsigned int)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl prefix:unsigned int" [],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl count:uint8_t" []],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
          .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [a,b],c]]]]] => do
    return [← operation a,← operation b,← operation c]
  | _ => none

theorem vector_decoded : (decodeVector importedSkipVector).isSome = true := by rfl
def vectorOps := (decodeVector importedSkipVector).get vector_decoded

theorem vector_round_trip :
    decodeVector (RestrictedC.Verifier.Walk.skipVector.tree false) = some vectorOps := by
  rw [← RestrictedC.Verifier.Walk.skip_vector_source]
  exact (Option.some_get vector_decoded).symm

end RegScript.CSource.BaseScan
