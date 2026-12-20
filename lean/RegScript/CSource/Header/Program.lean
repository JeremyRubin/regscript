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

/-- All projections must succeed on the same function. Dispatch checks
the surrounding tests and fallthrough. Layout checks the reader and
position updates, including the stores inside REPEAT. The remaining
statements are checked at the sites selected by HeaderArms. -/
def decode (t : Tree) : Option Program := do
  let dispatch ← HeaderDispatch.decode t
  let layout ← HeaderLayout.decode t
  let a ← (Clang.read t).bind HeaderArms.extract
  return ⟨dispatch,layout,← HeaderControl.decodeRepeat a.repeatBody,
    ← HeaderControl.decodeBranch a.branch,← HeaderOrdinary.decodeBase a.base,
    ← HeaderOrdinary.decodePolicy a.kind a.site a.policy,← HeaderBatch.decode a.batch,
    ← HeaderInvoke.decode a.call,← HeaderBank.decode a.bank⟩

def program : Program :=
  ⟨HeaderDispatch.fields,HeaderLayout.plan,HeaderControl.loop,HeaderControl.branch,
   HeaderOrdinary.base,HeaderOrdinary.policy,HeaderBatch.plan,HeaderInvoke.plan,HeaderBank.plan⟩

theorem round_trip : decode (walkHeader.tree false) = some program := by
  simp only [decode,HeaderDispatch.round_trip,HeaderLayout.round_trip,HeaderArms.round_trip,
    bind,Option.bind_some]
  rw [← Option.some_get HeaderControl.repeat_decoded,
    ← Option.some_get HeaderControl.branch_decoded,← Option.some_get HeaderOrdinary.base_decoded,
    ← Option.some_get HeaderOrdinary.policy_decoded,← Option.some_get HeaderBatch.decoded,
    ← Option.some_get HeaderInvoke.decoded,← Option.some_get HeaderBank.decoded]
  rfl

theorem imported : decode importedWalkHeader = some program := by
  rw [walk_header_source,round_trip]

set_option maxRecDepth 16384

private theorem header_mem : walkHeader ∈ Clang.Release.generators :=
  Walk.generated _ ⟨10,by decide⟩ rfl

def code := Dispatch.selectedTree walkHeader header_mem

/-- The execution arms share one function, including its debit, calls
and operand order. Decode them together from the selected program. -/
theorem selected_ok : decode code.val = some program := by
  have same : code.val = walkHeader.tree false :=
    (Dispatch.generator_iff header_mem _).mp code.property
  rw [same,round_trip]

def selected := (decode code.val).get (Option.isSome_of_eq_some selected_ok)

theorem selected_eq : selected = program := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.HeaderProgram
