namespace RegScript.CSource.Driver

inductive Status where
  | invalid | complete | marker | more
  deriving DecidableEq, Repr

structure StartBody where
  position : UInt64
  depthAndLoops : UInt32
  definition : Bool

inductive ReturnExpr where
  | outcome
  | constant (s : Status)
  deriving DecidableEq

def ReturnExpr.eval : ReturnExpr → Status → Status
  | .outcome, r => r
  | .constant c, _ => c

/-- The supported C subset allocates the two locals, initializes with
start_walk, assigns the result of walk_step in a do/while, and returns an
outcome. The generator supplies the calls and the two local identities. -/
structure Loop where
  repeatOnEqual : Bool
  compareWith : Status
  result : ReturnExpr
  deriving DecidableEq

def startBody : StartBody := ⟨0, 0, false⟩
def driver : Loop := ⟨true, .more, .outcome⟩

end RegScript.CSource.Driver

namespace RegScript.CSource.Step

inductive Test where
  | hasHeader | empty | visits | again | layout | target | execute | falseArm

inductive Action where
  | reader | header | returnHeader | complete | more | frame | decLoops | start | width
  | addResult | next | inLoop | outer | falseLimit | pos | limit | decDepth

inductive Code where
  | act (action : Action)
  | seq (a b : Code)
  | single (c : Test) (a : Action)
  | branch (c : Test) (yes : Code)
  | elseIf (a : Test) (yes : Code) (b : Test) (other : Code)

local infixr:60 " >>. " => Code.seq

def body : Code :=
  .act .reader >>.
  .branch .hasHeader (.act .header >>. .act .returnHeader) >>.
  .branch .empty (.act .complete) >>.
  .act .frame >>.
  .elseIf .visits
    (.single .again .more >>. .act .decLoops >>.
      .elseIf .layout
        (.act .start >>. .act .width >>. .single .target .addResult >>. .act .next)
        .execute (.act .inLoop >>. .act .outer))
    .falseArm (.act .falseLimit >>. .act .more) >>.
  .act .pos >>. .act .limit >>. .act .decDepth >>. .act .more

end RegScript.CSource.Step
