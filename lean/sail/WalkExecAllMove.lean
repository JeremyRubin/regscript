import WalkExecAllMoveStep
import WalkExecAllMoveShort

/-! Compare the linked MOVE handler with the release operation after
  dispatch, including missing sources and insufficient operand budget. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {lengths storage slots pos cursor : Nat} {st : State}
  {k : Scope} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {b sel : UInt8} {rest xs : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source writer cell : Nat}

private theorem residentValue (data : Cells e lengths storage st a)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (ord : Option Nat) (other : ¬(64 ≤ sel.toNat ∧ sel.toNat < 128))
    (fits : 32 ≤ sel.toNat → sel.toNat < 48 → RestrictedC.zeroLength sel.toNat ≤ e.width)
    (hit : SourceOp.value st.registers st.banks ord sel = some xs) :
    AssignValue e.width st.registers ord sel xs := by
  have bound := data.sourceBound arena ord sel xs hit
  unfold SourceOp.value at hit
  by_cases src : sel.toNat < 15
  · rw [dif_pos src] at hit
    exact .register src (Option.some.inj hit) bound
  rw [dif_neg src, if_neg other] at hit
  unfold SourceOp.immediateValue at hit
  split at hit
  · rename_i literal
    cases hit
    exact .literal literal.1 literal.2
  split at hit
  · rename_i zero
    cases hit
    exact .zero zero.1 zero.2 (fits zero.1 zero.2)
  split at hit
  · obtain ⟨_, active, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .ordinal (by assumption) active
  contradiction

variable (address : e.addr = 0x1b078)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
  (dispatch : MoveCode e.text e.start byte policy)
  (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
  (access : SourceOp.AccessCode (loadLinked e.text 0) source)
  (entry : DequeCaller e.domain e.v e.caller e.pc)
  (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
  (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
  (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-768 ∨ e.v 2+22576 ≤ e.workspace)
  (endPtr : e.workspace+(4080+15*e.width) < 2^64)
  (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
    e.addr e.bytes.length)
  (copy : CopyEffects effects)

include address code dispatch linked access entry space arena gap endPtr copy

theorem Paid.missingMove
    (h : Paid e (invariant e (Cells e lengths storage)) k pos b (0x15::sel::rest)
      st s a z work calls cursor w)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (missing : SourceOp.value st.registers st.banks k.ids.head? sel = none) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [0x15,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  have ctrl : Control e (Cells e lengths storage) := Cells.control entry arena gap endPtr space
  have step := h.op
  rw [address] at step code
  have writes := h.writes.control.range
  have fail := step.missingMove code dispatch linked access entry space
    (OperandReads.keep (ctrl.reads h.data.2) writes) family
    (by rw [h.writes.ordinal entry, h.before.walk.2.ordinal h.before.idle]; exact missing)
    (Suspended.rest_after h.before.head)
  rw [copy k.ids pos b sel none (dispatchState st) family dst missing
    (fun _ impossible => by cases impossible) h.data.2.clean, Option.bind_none]
  exact Link.ThroughMoves.done (h.before.reject (fail.prepend writes))

theorem Paid.shortMove
    (h : Paid e (invariant e (Cells e lengths storage)) k pos b (0x15::sel::rest)
      st s a z work calls cursor w)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (value : SourceOp.value st.registers st.banks k.ids.head? sel = some xs)
    (short : (dispatchState st).remaining < VM.units xs.length) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [0x15,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  have ctrl : Control e (Cells e lengths storage) := Cells.control entry arena gap endPtr space
  have step := h.op
  rw [address] at step code
  have writes := h.writes.control.range
  have fail := step.shortMove (xs := xs) code dispatch linked access entry space
    (OperandReads.keep (ctrl.reads h.data.2) writes) family
    (by rw [h.writes.ordinal entry, h.before.walk.2.ordinal h.before.idle]; exact value)
    (by rw [← dispatchState.balance h.before.balance.symm h.funded]; exact short)
    (Suspended.rest_after h.before.head)
  rw [copy k.ids pos b sel (some xs) (dispatchState st) family dst value
    (fun ys found => h.data.2.sourceBound arena _ _ ys (value.trans found)) h.data.2.clean,
    Option.bind_some, meteredCost, if_neg (Nat.not_le_of_lt short)]
  exact Link.ThroughMoves.done (h.before.reject (fail.prepend writes))

include apart

theorem PaidStep.move
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (other : ¬(64 ≤ sel.toNat ∧ sel.toNat < 128))
    (fits : 32 ≤ sel.toNat → sel.toNat < 48 → RestrictedC.zeroLength sel.toNat ≤ e.width) :
    PaidStep e (invariant e (Cells e lengths storage)) effects defs k pos b (0x15::sel::rest)
      (effects.ordinary k.ids pos b [0x15,sel])
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  intro st s a z work calls cursor w h
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    exact h.missingMove address code dispatch linked access entry space arena gap endPtr
      copy family dst value
  | some xs =>
    exact h.moveValue address code dispatch linked access entry space arena gap endPtr
      apart copy family dst (residentValue h.data.2 arena _ other fits value)

theorem PaidStep.move520 (width : e.width = 520)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (other : ¬(64 ≤ sel.toNat ∧ sel.toNat < 128)) :
    PaidStep e (invariant e (Cells e lengths storage)) effects defs k pos b (0x15::sel::rest)
      (effects.ordinary k.ids pos b [0x15,sel])
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) :=
  PaidStep.move address code dispatch linked access entry space arena gap endPtr apart copy
    family dst other fun _ _ => Nat.le_trans (RestrictedC.zeroLength_bound _) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
