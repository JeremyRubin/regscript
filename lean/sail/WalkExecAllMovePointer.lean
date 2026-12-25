import WalkExecStackBounds
import SourceRead

/-! Preserve the address returned by rs_source for a register
  or an immediate. The linked push can then check its own frame and
  length writes against the bytes it is about to copy. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp ReleaseBatch

variable {domain : Nat → Prop} {v t caller : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {back workspace slots width source fuel pc : Nat} {sel : UInt8} {ord : Option Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank} {xs : Bytes}

def DirectPointer (v : Registers) (workspace width p : Nat) (xs : Bytes) :=
  (workspace+4080 ≤ p ∧ p+xs.length ≤ workspace+4080+15*width) ∨
  (p = v 10+72 ∧ xs.length = 1) ∨ (0x1b2bc ≤ p ∧ p+xs.length ≤ 0x1b3cc) ∨
  (v 2+10590 ≤ p ∧ p+xs.length ≤ v 2+18390)

private theorem immediatePointer
    (machine : t 10 = v 10)
    (common : SourceOp.Code (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source t m)
    (abi : SourceOp.Args t pc sel) (input : Inputs domain t m ord)
    (large : ¬ sel.toNat < 15) (value : immediateValue ord sel = some xs) :
    ∃ p, Back text domain s t pc 1 (output t p xs.length m) ∧
      Borrow domain (output t p xs.length m) p xs ∧ MeterClear (t 10) p xs.length ∧
      DirectPointer v workspace width p xs := by
  have route := common.select image hit abi
  rw [block, if_neg large] at route
  have := input.safe
  have := input.meter
  unfold immediateValue at value
  split at value
  · rename_i small
    cases value
    rw [if_pos small] at route
    have byte := input.constants.small (sel.toNat-16) (by omega)
    exact ⟨_, common.small image route abi small.1 small.2,
      byte.stored (by rw [List.length_singleton]; omega),
      by unfold MeterClear; rw [List.length_singleton]; omega,
      .inr (.inr (.inl (by rw [List.length_singleton]; omega)))⟩
  rename_i other
  rw [if_neg other] at route
  split at value
  · rename_i zeros
    cases value
    rw [if_pos zeros] at route
    have bound := RestrictedC.zeroLength_bound sel.toNat
    have span := common.zeroSpan image route abi
      (fun k lo hi => input.machine k (by omega) (by omega)) rfl input.deque input.constants
    refine ⟨0x1b2cc, ?_, (input.constants.zeroSpan _ bound).stored ?_, ?_, .inr (.inr (.inl ?_))⟩
    · rwa [List.length_replicate]
    · rw [List.length_replicate]; omega
    · unfold MeterClear; rw [List.length_replicate]; omega
    rw [List.length_replicate]; omega
  rename_i nonzero
  rw [if_neg nonzero] at route
  split at value
  · rename_i loop
    obtain ⟨i, rfl, rfl⟩ := Option.map_eq_some_iff.mp value
    rw [if_pos loop] at route
    have span := common.loopIndex image route abi
      (fun k lo hi => input.machine k (by omega) (by omega)) rfl
    rw [if_neg (mt input.active.mp (by simp))] at span
    exact ⟨_, span, input.current abi, by unfold MeterClear; omega,
      .inr (.inl ⟨by rw [machine], rfl⟩)⟩
  contradiction

theorem CallRegisters.movePointer (regs : CallRegisters v m workspace width file)
    (entry : DequeCaller domain v caller back)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-writerDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (machine : t 10 = v 10) (scratch : v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2)
    (common : SourceOp.Code (loadLinked text 0) source) (access : AccessCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source t m)
    (abi : SourceOp.Args t pc sel) (input : Inputs domain t m ord)
    (other : ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128))
    (value : SourceOp.value file banks ord sel = some xs) :
    ∃ p, Back text domain s t pc 1 (output t p xs.length m) ∧
      Borrow domain (output t p xs.length m) p xs ∧ MeterClear (t 10) p xs.length ∧
      DirectPointer v workspace width p xs := by
  unfold SourceOp.value at value
  rw [if_neg other] at value
  by_cases small : sel.toNat < 15
  · rw [dif_pos small] at value
    cases value
    let r : Register := ⟨sel.toNat, small⟩
    obtain ⟨returned, borrow, meter⟩ :=
      access.registers.pointer common image hit abi small entry arena regs machine (by omega) endPtr
    refine ⟨_, returned, borrow, meter, ?_⟩
    have := CellWrite.residentBound (width := width) small
    have slot := (regs.view.live r).fits
    change (file ⟨sel.toNat, small⟩).length ≤ if dirtyBit v m sel.toNat then 520 else width at slot
    unfold DirectPointer regBytes
    split at slot <;> rename_i flag
    · rw [if_pos flag]
      unfold CellWrite.payload
      omega
    rw [if_neg flag]
    unfold CellWrite.residentPtr
    omega
  rw [dif_neg small] at value
  exact immediatePointer machine common image hit abi input small value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
