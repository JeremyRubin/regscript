import RegScript.CSource.Walk.Code
import RegScript.CSource.Header.Dispatch
import RegScript.CSource.Header.Layout
import RegScript.CSource.Header.Control
import RegScript.CSource.Header.Ordinary
import RegScript.CSource.Header.Bank
import RegScript.CSource.Header.Batch
import RegScript.CSource.Header.Invoke

namespace RegScript.CSource.HeaderProgram
open RestrictedC.Verifier.Walk (walkHeader importedWalkHeader walk_header_source)

structure Program where
  dispatch : HeaderDispatch.Fields
  layout : HeaderLayout.Plan
  loop : HeaderControl.RepeatPlan
  branch : HeaderControl.BranchPlan
  base : HeaderOrdinary.Handler
  policy : HeaderOrdinary.Handler
  batch : HeaderBatch.Plan
  call : HeaderInvoke.Plan
  bank : HeaderBank.Plan

/-- Dispatch, layout and operand readers all see the same branches,
including both consumers of the statements inside REPEAT. -/
private def lower (a : HeaderArms.Arms) : Option Program := do
  let dispatch ← HeaderDispatch.decode a
  let layout ← HeaderLayout.decode a
  return ⟨dispatch,layout,← HeaderControl.decodeRepeat a.repeatBody,
    ← HeaderControl.decodeBranch a.branch,← HeaderOrdinary.decodeBase a.base,
    ← HeaderOrdinary.decodePolicy a.kind a.site a.policy,← HeaderBatch.decode a.batch,
    ← HeaderInvoke.decode a.call,← HeaderBank.decode a.bank⟩

def decode (p : RestrictedC.Verifier.Program) := (HeaderArms.extract p).bind lower

def program : Program :=
  ⟨HeaderDispatch.fields,HeaderLayout.plan,HeaderControl.loop,HeaderControl.branch,
   HeaderOrdinary.base,HeaderOrdinary.policy,HeaderBatch.plan,HeaderInvoke.plan,HeaderBank.plan⟩

theorem round_trip : (Clang.read (walkHeader.tree false)).bind decode = some program := by
  change (Clang.read (walkHeader.tree false)).bind (fun p => (HeaderArms.extract p).bind lower) = _
  rw [← Option.bind_assoc,HeaderArms.round_trip,Option.bind_some]
  simp only [lower,HeaderDispatch.decoded,HeaderLayout.decoded,bind,Option.bind_some]
  rw [← Option.some_get HeaderControl.repeat_decoded,
    ← Option.some_get HeaderControl.branch_decoded,← Option.some_get HeaderOrdinary.base_decoded,
    ← Option.some_get HeaderOrdinary.policy_decoded,← Option.some_get HeaderBatch.decoded,
    ← Option.some_get HeaderInvoke.decoded,← Option.some_get HeaderBank.decoded]
  rfl

theorem imported : (Clang.read importedWalkHeader).bind decode = some program := by
  rw [walk_header_source,round_trip]

set_option maxRecDepth 16384

private theorem header_mem : walkHeader ∈ Clang.Release.generators :=
  Walk.generated _ ⟨10,by decide⟩ rfl

theorem read_iff (t : Tree) :
    Clang.read t = Dispatch.lookup "walk_header" ↔ t = importedWalkHeader := by
  rw [walk_header_source]
  exact Dispatch.generator_iff header_mem t

theorem selected_ok : (Dispatch.lookup "walk_header").bind decode = some program := by
  rw [← (read_iff _).mpr rfl,imported]

def selected := ((Dispatch.lookup "walk_header").bind decode).get (Option.isSome_of_eq_some selected_ok)

theorem selected_eq : selected = program := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.HeaderProgram
