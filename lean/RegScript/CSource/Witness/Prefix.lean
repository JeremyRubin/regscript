import RegScript.CSource.Witness.Loop

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Retain the surrounding statements for composition with the parameter
guards and control checks. Use the positional binding of both size_t
arguments. -/
structure Prefix where
  guards : List Tree
  body : List Statement
  rest : List Tree

def extract : Tree → Option Prefix
  | .node "FunctionDecl static verify_input:_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"
      [.node "ParmVarDecl w:RsWorkspace *" [], .node "ParmVarDecl v:const RsVerifier *" [],
       .node "ParmVarDecl items:const RsSpan *" [], .node "ParmVarDecl count:size_t" [],
       .node "ParmVarDecl physical_program_bytes:size_t" [],
       .node "ParmVarDecl remaining_ticks:const uint32_t *" [], .node "ParmVarDecl result:RsResult *" [],
       .node "CompoundStmt" (a :: b :: c ::
         .node "DeclStmt" [.node "VarDecl physical:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
           [.node "IntegerLiteral 1:int" []]]] :: forStmt :: rest)] => do
    return ⟨[a,b,c], ← decode forStmt, rest⟩
  | _ => none

theorem decoded : (extract source).isSome = true := by rfl

def program := (extract source).get decoded

end RegScript.CSource.Witness
