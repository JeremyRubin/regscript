import RegScript.CSource.Walk.Code
import RegScript.CSource.Header.Dispatch
import RegScript.CSource.Header.Control
import RegScript.CSource.Header.Ordinary
import RegScript.CSource.Header.Bank
import RegScript.CSource.Header.Batch
import RegScript.CSource.Header.Invoke

namespace RegScript.CSource.HeaderProgram
open RestrictedC.Verifier.Walk (walkHeader importedWalkHeader walk_header_source
  packedControl packedPolicy importedPackedControl importedPackedPolicy packed_control_source packed_policy_source)

structure Program where
  dispatch : HeaderDispatch.Fields
  loop : HeaderControl.RepeatPlan
  branch : HeaderControl.BranchPlan
  base : HeaderOrdinary.Handler
  policy : HeaderOrdinary.Handler
  batch : HeaderBatch.Plan
  call : HeaderInvoke.Plan
  bank : HeaderBank.Plan

/-- Dispatch and operand readers see the same branches. -/
private def lower (packed : PackedArms.Arms) (a : HeaderArms.Arms) : Option Program := do
  let dispatch ← HeaderDispatch.decode a packed
  return ⟨dispatch,← HeaderControl.decodeRepeat a.repeatBody,
    ← HeaderControl.decodeBranch a.branch,← HeaderOrdinary.decodeBase a.base,
    ← HeaderOrdinary.decodePolicy a.kind a.policy,← HeaderBatch.decode packed.batch,
    ← HeaderInvoke.decode packed.call,← HeaderBank.decode packed.bank⟩

def decode (header control policy : Option RestrictedC.Verifier.Program) := do
  let packed ← PackedArms.extract (← control) (← policy)
  lower packed (← HeaderArms.extract (← header))

def program : Program :=
  ⟨HeaderDispatch.fields,HeaderControl.loop,HeaderControl.branch,
   HeaderOrdinary.base,HeaderOrdinary.policy,HeaderBatch.plan,HeaderInvoke.plan,HeaderBank.plan⟩

theorem round_trip : decode (Clang.read (walkHeader.tree false))
    (Clang.read (packedControl.tree false)) (Clang.read (packedPolicy.tree false)) = some program := by
  have bridge : ∀ x y z : Option RestrictedC.Verifier.Program,
      decode x y z = (y.bind fun c => z.bind fun p => PackedArms.extract c p).bind
        (fun arms => (x.bind HeaderArms.extract).bind (lower arms)) := by
    intro x y z
    simp only [decode,bind,Option.bind_assoc]
  rw [bridge]
  change (PackedArms.read (packedControl.tree false) (packedPolicy.tree false)).bind _ = _
  rw [PackedArms.round_trip,Option.bind_some,HeaderArms.round_trip,Option.bind_some]
  simp only [lower,HeaderDispatch.decoded,bind,Option.bind_some]
  rw [← Option.some_get HeaderControl.repeat_decoded,
    ← Option.some_get HeaderControl.branch_decoded,← Option.some_get HeaderOrdinary.base_decoded,
    ← Option.some_get HeaderOrdinary.policy_decoded,← Option.some_get HeaderBatch.decoded,
    ← Option.some_get HeaderInvoke.decoded,← Option.some_get HeaderBank.decoded]
  rfl

theorem imported : decode (Clang.read importedWalkHeader)
    (Clang.read importedPackedControl) (Clang.read importedPackedPolicy) = some program := by
  rw [walk_header_source,packed_control_source,packed_policy_source,round_trip]

set_option maxRecDepth 16384

private theorem header_mem : walkHeader ∈ Clang.Release.generators :=
  Walk.generated _ ⟨9,by decide⟩ rfl

theorem read_iff (t : Tree) :
    Clang.read t = Dispatch.lookup "walk_header" ↔ t = importedWalkHeader := by
  rw [walk_header_source]
  exact Dispatch.generator_iff header_mem t

def selectedProgram := decode (Dispatch.lookup "walk_header")
  (Dispatch.lookup "packed_control") (Dispatch.lookup "packed_policy")

theorem selected_ok : selectedProgram = some program := by
  have control : Clang.read (packedControl.tree false) = Dispatch.lookup "packed_control" :=
    (Dispatch.generator_iff (Walk.generated packedControl ⟨19,by decide⟩ rfl) _).mpr rfl
  have policy : Clang.read (packedPolicy.tree false) = Dispatch.lookup "packed_policy" :=
    (Dispatch.generator_iff (Walk.generated packedPolicy ⟨3,by decide⟩ rfl) _).mpr rfl
  rw [selectedProgram,← (read_iff _).mpr rfl,← control,← policy,
    ← packed_control_source,← packed_policy_source,imported]

def selected := selectedProgram.get (Option.isSome_of_eq_some selected_ok)

theorem selected_eq : selected = program := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.HeaderProgram
