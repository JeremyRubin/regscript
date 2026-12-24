import SourceBankDirection
import SourceBankFixed

/-! Match all bank selectors to their release value, including
  missing banks, inactive loops and positions outside the live count. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
  {ord : Option Nat} {bank : ReleaseMachine.Bank} {st : ReleaseMachine.State}
variable {banks : List ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {row i : Nat}

theorem BankCode.inLoop (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (slots : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : BankAt text domain s v m pool sel (source+120))
    (abi : Args v pc sel) (data : Inputs domain v m ord)
    (memory : Banks domain m v pool lengths arena banks)
    (hi : sel.toNat < 128) (indirect : ¬ bankMode sel ≤ 5) :
    Reads text domain s v pc m (bankValue banks ord sel) := by
  rw [bankValue, requested, if_neg indirect]
  have active := code.checkActive common image hit abi data
  cases ord with
  | none =>
    rw [if_pos rfl] at active
    exact active
  | some i =>
    rw [if_neg (by simp)] at active
    rw [Option.bind_some]
    have gate := code.checkId (loop := true) common image active abi memory
    by_cases existsId : bankId sel < banks.length
    · rw [if_pos existsId] at gate
      obtain ⟨_, _, cells⟩ := memory.cells _ _ (List.getElem?_eq_getElem existsId)
      rw [List.getElem?_eq_getElem existsId, Option.bind_some]
      have bounds := code.checkLoop common image gate abi data hi cells.data memory.room
      split <;> rename_i h
      · rw [if_pos h] at bounds
        have kind : bankMode sel = 6 ∨ bankMode sel = 7 := by
          have : bankMode sel < 8 := Nat.mod_lt _ (by decide)
          omega
        have ready := code.loopSlot image bounds memory cells.data.countBound h kind
        exact cells.read slots image abi ready (by unfold position; split <;> omega)
      rw [if_neg h] at bounds
      exact bounds
    rw [if_neg existsId] at gate
    rw [List.getElem?_eq_none (by omega)]
    exact gate

theorem BankCode.read (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (slots : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source v m)
    (abi : Args v pc sel) (data : Inputs domain v m ord)
    (memory : Banks domain m v pool lengths arena banks)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    Reads text domain s v pc m (bankValue banks ord sel) := by
  have route := common.select image hit abi
  rw [block, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨lo,hi⟩] at route
  have entry := code.select image route abi data memory lo hi
  by_cases direct : bankMode sel ≤ 5
  · rw [if_pos direct] at entry
    exact code.direct common slots image entry abi memory hi direct
  rw [if_neg direct] at entry
  exact code.inLoop common slots image entry abi data memory hi direct

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
