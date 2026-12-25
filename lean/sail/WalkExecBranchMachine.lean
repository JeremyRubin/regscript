import WalkExecBranchRegister
import WalkExecMeteredCost

/-! Compare register IF with the release action. Bad operand lengths
  and exhausted budgets reach cleanup. Both valid arms expose the
  same register view and the updated receipt. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
variable {policy take workspace slots width : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}

theorem MeteredEffects.registerIf
    (model : MeteredEffects e) (small : sel.toNat < 15)
    (ids : List Nat) (depth pos : Nat) (read : x.Read bs) :
    (ReleaseControl.frame dir definition ids.length 0x53 (sel::bs)).bind
        (ReleaseReplay.enter e invoke ids depth pos 0x53 st) =
      if st.remaining = 0 then none
      else (ReleaseControl.branchTruth sel (st.registers ⟨sel.toNat, small⟩)).map fun yes =>
        .branch yes {st with remaining := st.remaining-1, dispatched := st.dispatched+1} := by
  rw [read.frame, Option.bind_some, ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · rw [if_neg (by omega)]
    simp [model.dispatch, model.source, ReleaseMachine.source, small, Option.map_eq_bind]
    rfl
  rw [if_pos (by omega)]
  rfl

theorem AtRange.registerIf
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (small : sel.toNat < 15)
    (arena : ArenaSpace domain v workspace slots width)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (regs : CallRegisters v m workspace width st.registers)
    (balance : work.remaining.toNat = st.remaining) (counter : calls = st.dispatched.toUInt32)
    (model : MeteredEffects e) (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (dir : ReleaseControl.Directory) (definition : Option Nat) :
    ∃ a, match (ReleaseControl.frame dir definition ids.length 0x53 (sel::bs)).bind
        (ReleaseReplay.enter e invoke ids (ifs frames) cur.pos 0x53 st) with
      | none => RangeWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false
      | some (.branch yes u) =>
          ControlWrites v a m ∧
          AtRange text domain s v caller pc site start owner program count addr bytes
            (cur.branchArm x yes) fs (branchFrame cur x::frames) ids a
            (Batch.unitCost work) (calls+1) ∧
          CallRegisters v a workspace width u.registers ∧
          (Batch.unitCost work).remaining.toNat = u.remaining ∧ calls+1 = u.dispatched.toUInt32
      | some _ => False := by
  have result := before.branch
    (answer := ReleaseControl.branchTruth sel (st.registers ⟨sel.toNat, small⟩))
    code linked entry (fun f h => Nat.le_of_lt (deep f h)) room head read (fun args call change access =>
      ⟨_, (regs.control arena entry change).branchSource access.registers small arena entry endPtr
        args call, rfl⟩)
  rw [model.registerIf small ids (ifs frames) cur.pos read, ← balance]
  by_cases empty : work.remaining.toNat = 0
  · rw [if_pos empty] at result ⊢
    exact result
  rw [if_neg empty] at result ⊢
  cases selected : ReleaseControl.branchTruth sel (st.registers ⟨sel.toNat, small⟩) with
  | none =>
    rw [selected] at result
    exact result
  | some yes =>
    rw [selected] at result
    obtain ⟨a, same, _, next⟩ := result
    refine ⟨a, same, next, regs.control arena entry same, unit_remaining empty, ?_⟩
    rw [counter]
    exact (UInt32.ofNat_add _ _).symm

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
