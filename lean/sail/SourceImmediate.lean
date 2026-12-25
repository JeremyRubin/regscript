import SourceBorrow
import RegScript.ReleaseMachine

/-! For selectors outside register and bank ranges, relate the
  linked result to the release value without changing the abstract
  machine state. This includes all unassigned selector bytes. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {ord : Option Nat} {b : UInt8} {st : ReleaseMachine.State}

def Immediate (sel : UInt8) := 15 ≤ sel.toNat ∧ ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128)

def immediateValue (ord : Option Nat) (sel : UInt8) : Option (List UInt8) :=
  if 16 ≤ sel.toNat ∧ sel.toNat < 32 then some [(sel.toNat-16).toUInt8]
  else if 32 ≤ sel.toNat ∧ sel.toNat < 48 then some (List.replicate (RestrictedC.zeroLength sel.toNat) 0)
  else if sel.toNat = 48 then ord.map (fun i => [i.toUInt8])
  else none

theorem Immediate.release (h : Immediate sel) (ord : Option Nat) (st : ReleaseMachine.State) :
    ReleaseMachine.source ord sel st = (immediateValue ord sel).map (fun bs => (bs, st)) := by
  unfold ReleaseMachine.source immediateValue
  dsimp only
  rw [dif_neg (Nat.not_lt.mpr h.1)]
  split
  · rfl
  split
  · rfl
  split
  · cases ord <;> rfl
  rw [guard, if_neg h.2]
  rfl

structure Inputs (domain : Nat → Prop) (v : Registers) (m : RAM) (ord : Option Nat) : Prop where
  machine : Mapped domain 360 (v 10)
  deque : readLE m 8 (v 10+352) ≠ 0
  active : readLE m 1 (v 10+73) = 0 ↔ ord = none
  ordinal : ∀ i, ord = some i → readLE m 1 (v 10+72) = i
  constants : Tables domain m
  away : v 12+16 ≤ v 10 ∨ v 10+360 ≤ v 12
  safe : v 12+16 ≤ 0x1b2bc ∨ 0x1b3cc ≤ v 12
  meter : v 10+24 ≤ 0x1b2bc ∨ 0x1b3cc ≤ v 10+16

theorem Inputs.current (data : Inputs domain v m (some len)) (abi : Args v pc sel) :
    Borrow domain (output v (v 10+72) 1 m) (v 10+72) [len.toUInt8] := by
  have := abi.machine
  have := data.away
  have eq := data.ordinal len rfl
  have fits : len < 256 := eq ▸ read_fits m 1 _
  apply Borrow.stored (bs := [len.toUInt8])
  · apply Borrow.one (by omega) (fun k lo hi => data.machine k (by omega) (by omega))
    exact eq.trans (by simp [Nat.mod_eq_of_lt fits])
  simp only [List.length_singleton]
  omega

theorem Code.immediate (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel source v m) (abi : Args v pc sel)
    (data : Inputs domain v m ord) (kind : Immediate sel) :
    Reads text domain s v pc m (immediateValue ord sel) := by
  have route := code.select image hit abi
  have safe := data.safe
  have := data.meter
  rw [block, if_neg (Nat.not_lt.mpr kind.1)] at route
  unfold immediateValue
  split
  · rename_i literal
    rw [if_pos literal] at route
    have result := code.small image route abi literal.1 literal.2
    refine ⟨_, result, (data.constants.small (sel.toNat-16) (by omega)).stored ?_, ?_⟩
    · rw [List.length_singleton]; omega
    unfold MeterClear
    rw [List.length_singleton]
    omega
  rename_i other
  rw [if_neg other] at route
  split
  · rename_i zeros
    rw [if_pos zeros] at route
    have result := code.zeroSpan image route abi
      (fun k lo hi => data.machine k (by omega) (by omega)) rfl data.deque data.constants
    have bound := RestrictedC.zeroLength_bound sel.toNat
    refine ⟨0x1b2cc, ?_, (data.constants.zeroSpan _ bound).stored ?_, ?_⟩
    · rwa [List.length_replicate]
    · rw [List.length_replicate]; omega
    unfold MeterClear
    rw [List.length_replicate]
    omega
  rename_i nonzero
  rw [if_neg nonzero] at route
  split
  · rename_i loop
    rw [if_pos loop] at route
    have result := code.loopIndex image route abi
      (fun k lo hi => data.machine k (by omega) (by omega)) rfl
    cases ord with
    | none =>
      rw [if_pos (data.active.mpr rfl)] at result
      exact result
    | some i =>
      rw [if_neg (mt data.active.mp (by simp))] at result
      exact ⟨_, result, data.current abi, by unfold MeterClear; omega⟩
  rename_i rest
  rw [if_neg rest, if_neg kind.2] at route
  obtain ⟨_, _, fields, entry⟩ := route
  exact code.missing image entry abi fields.saved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
