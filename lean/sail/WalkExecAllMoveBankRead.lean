import WalkExecAllMoveBankData

/-! Resolve an available bank source to the exact returned span and
  show that the selected bytes survive the deeper write_cell call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp

variable {domain : Nat → Prop} {v t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {workspace width lengths arena source fuel pc count first i : Nat} {sel : UInt8} {ord : Option Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseMachine.Bank} {xs : List UInt8}

private theorem bankReady
    (common : SourceOp.Code (loadLinked text 0) source) (code : BankCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source t m)
    (abi : SourceOp.Args t pc sel) (input : Inputs domain t m ord)
    (memory : Banks domain m t (poolBase v) lengths arena banks)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128)
    (age : requested (bankMode sel) ord = some i) (existsId : bankId sel < banks.length)
    (data : SourceOp.Row domain m (poolBase v+24 * bankId sel) arena b first count)
    (live : i < count) :
    ReadySlot text domain s t m source (poolBase v+24 * bankId sel) arena lengths
      (position (bankMode sel) count i) := by
  have route := common.select image hit abi
  rw [block, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨lo,hi⟩] at route
  have entry := code.select image route abi input memory lo hi
  by_cases direct : bankMode sel ≤ 5
  · rw [if_pos direct] at entry
    rw [requested, if_pos direct] at age
    cases age
    have gate := code.checkId (loop := false) common image entry abi memory
    rw [if_pos existsId] at gate
    have bounds := code.checkFixed common image gate abi hi data memory.room
    rw [if_pos live] at bounds
    rw [position, if_neg (by omega)]
    exact code.toSlot image bounds memory data.countBound live
  rw [if_neg direct] at entry
  rw [requested, if_neg direct] at age
  subst ord
  have active := code.checkActive common image entry abi input
  rw [if_neg (by simp)] at active
  have gate := code.checkId (loop := true) common image active abi memory
  rw [if_pos existsId] at gate
  have bounds := code.checkLoop common image gate abi input hi data memory.room
  rw [if_pos live] at bounds
  have limit : bankMode sel < 8 := Nat.mod_lt _ (by decide)
  exact code.loopSlot image bounds memory data.countBound live (by omega)

theorem MoveBanks.read (view : MoveBanks domain v m workspace width lengths arena banks)
    (machine : t 10 = v 10) (scratch : v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2)
    (common : SourceOp.Code (loadLinked text 0) source) (access : AccessCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source t m)
    (abi : SourceOp.Args t pc sel) (input : Inputs domain t m ord)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128)
    (value : bankValue banks ord sel = some xs) :
    ∃ p, Back text domain s t pc 1 (output t p xs.length m) ∧
      Borrow domain (output t p xs.length m) p xs ∧ MeterClear (t 10) p xs.length ∧
      (xs.length ≠ 0 → p+xs.length ≤ v 2-execStackDepth ∨ v 2-736 ≤ p) ∧
      BankPointer domain v m lengths arena banks p xs := by
  have same := RangeWrites.refl v m
  have memory := view same.store same machine scratch
  simp only [bankValue, Option.bind_eq_some_iff] at value
  obtain ⟨i, age, bank, item, live⟩ := value
  split at live
  · rename_i valid
    obtain ⟨b, first, cells⟩ := memory.cells _ _ item
    have existsId := (List.getElem?_eq_some_iff.mp item).choose
    obtain ⟨_, _, _, fields, start⟩ := bankReady common access.banks image hit abi input memory
      lo hi age existsId cells.data valid
    have stored := cells.values _ _ live
    have found := access.slots.found image start fields cells.data
      (List.getElem?_eq_some_iff.mp live).choose stored
    obtain ⟨source, safe, clear⟩ := stored.span
    exact ⟨_, found.returned access.slots image abi, source.stored safe, clear,
      view.away machine scratch item cells live, _, bank, _, b, first, item, live, cells.data, rfl⟩
  contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
