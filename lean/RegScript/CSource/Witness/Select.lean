import RegScript.CSource.Witness.Operands
import RegScript.CSource.Witness.Prefix

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Check

structure Plan where
  code : Tree
  control : Tree
  hasAnnex : Tree
  annex : Tree
  badAnnex : Tree
  badControl : Tree
  badBalance : Tree
  denied : Tree
  rest : List Tree

private def rejection : Tree → Option Tree
  | .node "IfStmt" [guard, .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => some guard
  | _ => none

/-- Decode the statements after the size loop, including the initial
absent annex, control check, balance guard and callback. -/
def read : List Tree → Option Plan
  | .node "DeclStmt" [.node "VarDecl program:RsSpan" [p], .node "VarDecl control:RsSpan" [c],
      .node "VarDecl annex:RsSpan" [.node "InitListExpr:RsSpan"
        [.node "ImplicitCastExpr NullToPointer:const uint8_t *" [.node "IntegerLiteral 0:int" []],
         .node "ImplicitValueInitExpr:size_t" []]]] ::
    .node "IfStmt" [has, .node "CompoundStmt"
      [.node "BinaryOperator =:RsSpan" [.node "DeclRefExpr VarDecl annex:RsSpan" [],a],badA]] ::
    badC :: badB :: denied :: rest => do
    return ⟨p,c,has,a,← rejection badA,← rejection badC,← rejection badB,← rejection denied,rest⟩
  | _ => none

inductive Result where
  | rejected
  | accepted (code control : Buffer) (annex : Option Buffer) (rest : List Tree)

def checkControl (p : Plan) (auth : Authenticate) (s : Locals) : Option Result := do
  if ← test s auth p.badControl then return .rejected
  if ← test s auth p.badBalance then return .rejected
  if ← test s auth p.denied then return .rejected
  return .accepted s.code s.control s.annex p.rest

def check (p : Plan) (auth : Authenticate) (items : List Buffer)
    (physical : Nat) (ticks : Option UInt32) : Option Result := do
  let s : Locals := ⟨items.length,← item items p.code,← item items p.control,none,physical,ticks⟩
  if ← test s auth p.hasAnnex then
    let next := {s with annex := some (← item items p.annex)}
    if ← test next auth p.badAnnex then return .rejected
    checkControl p auth next
  else checkControl p auth s

/-- Unsupported syntax or an invalid load gives no result. The checked
C bodies reach either rejection or a specific authenticated branch. -/
def run (rest : List Tree) (auth : Authenticate) (items : List Buffer)
    (physical : Nat) (ticks : Option UInt32) : Option Result := do
  check (← read rest) auth items physical ticks

theorem decoded : (read program.rest).isSome = true := by rfl

def plan := (read program.rest).get decoded

end Check

end RegScript.CSource.Witness
