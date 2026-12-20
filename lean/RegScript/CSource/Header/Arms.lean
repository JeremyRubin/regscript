import RegScript.CSource.Header.Operands
import RegScript.CSource.Walk.Tests
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderArms
open RestrictedC.Verifier.Walk (importedWalkHeader)

set_option maxRecDepth 8192

/-- The bodies selected by the dispatch tests. The layout projection
covers the reader fetch and the two sets of counter updates. -/
structure Arms where
  repeatBody : Tree
  kind : Tree
  batch : Tree
  call : Tree
  bank : Tree
  site : Tree
  branch : Tree
  policy : Tree
  base : Tree

def extract : Tree → Option Arms
  | .node "FunctionDecl static inline walk_header:Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)" [
      _,_,_,_,_,.node "CompoundStmt" [_,_,_,_,_,_,_,.node "IfStmt" [_,rep,
        .node "IfStmt" [_,.node "CompoundStmt" [_,kind,
          .node "IfStmt" [_,.node "CompoundStmt" [_,batch,call,.node "IfStmt" [_,bank],site]],
          _,.node "IfStmt" [_,branch,policy]],base]],_]] =>
    some ⟨rep,kind,batch,call,bank,site,branch,policy,base⟩
  | _ => none

theorem extracted : (extract importedWalkHeader).isSome = true := by rfl

def arms := (extract importedWalkHeader).get extracted

theorem round_trip :
    extract (RestrictedC.Verifier.Walk.walkHeader.tree false) = some arms := by
  rw [← RestrictedC.Verifier.Walk.walk_header_source]
  exact (Option.some_get extracted).symm

end RegScript.CSource.HeaderArms
