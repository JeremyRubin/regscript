import RegScript.CSource.Physical.Source

namespace RegScript.CSource.Physical
open VM ReleaseMachine

variable {ctx : Invocation}

theorem register_size (m : Machine ctx) (r : Register) : ((view m).registers r).length ≤ 520 := by
  change (m.cells.view r).length ≤ 520
  have room : (m.cells.memory.length r.val).toNat ≤ ResidentRegisters.layout.width := m.cells.sizes r
  unfold ResidentRegisters.File.view MemoryServices.registers CellWrite.slotValue
  simp only [room,↓reduceIte,CellWrite.readBytes,List.length_map,List.length_range]
  exact m.cells.sizes r

theorem bank_size (m : Machine ctx) {b : Bank} (live : b ∈ (view m).banks)
    {v : Bytes} (value : v ∈ b.values) : v.length ≤ 520 := by
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp live
  obtain ⟨valid,sane⟩ := m.valid.1 d mem
  have fits := sane v value
  simp only [BankStorage.Shape.accepts,Bool.and_eq_true,decide_eq_true_eq] at fits
  exact Nat.le_trans fits.1 valid.2.2

private theorem sequence (a : Op α) (k : α → Op β) (s : State) :
    (a >>= k) s = (a s).bind (fun p => k p.1 p.2) := rfl

private theorem bank_read_size (m : Machine ctx) {id age : Nat} {v : Bytes} {t : State}
    (ok : ReleaseMachine.readBank id age (view m) = some (v,t)) : v.length ≤ 520 := by
  rw [ReleaseMachine.readBank,sequence] at ok
  obtain ⟨⟨_,_⟩,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  rw [sequence] at rest
  obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  rw [ReleaseMachine.peek,sequence] at read
  obtain ⟨⟨b,_⟩,found,item⟩ := Option.bind_eq_some_iff.mp read
  unfold ReleaseMachine.bank at found
  obtain ⟨_,slot,eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  apply bank_size m (List.mem_of_getElem? slot)
  cases get : BankStorage.peek b.values age with
  | none => rw [get] at item; cases item
  | some x =>
    rw [get] at item
    cases item
    exact List.mem_reverse.mp (List.mem_of_getElem? get)

theorem source_value_size {ord : Option Nat} {sel : UInt8} (m : Machine ctx)
    {t : State} {v : Bytes} (h : ReleaseMachine.source ord sel (view m) = some (v,t)) :
    v.length ≤ 520 := by
  unfold ReleaseMachine.source at h
  dsimp only at h
  split at h
  · cases h
    exact register_size m _
  split at h
  · cases h; simp
  split at h
  · cases h; rw [List.length_replicate]; omega
  split at h
  · rw [sequence] at h
    obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp h
    cases last; simp
  unfold guard at h
  split at h
  · rw [sequence] at h
    simp only [pure,StateT.pure,Option.bind_some] at h
    split at h
    · exact bank_read_size m h
    · cases ord with
      | none => cases h
      | some i =>
        rw [sequence] at h
        change (some (i,view m)).bind _ = _ at h
        simp only [Option.bind_some] at h
        rw [sequence] at h
        obtain ⟨⟨_,_⟩,found,rest⟩ := Option.bind_eq_some_iff.mp h
        unfold ReleaseMachine.bank at found
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp found
        cases eq
        split at rest
        · exact bank_read_size m rest
        · cases rest
  · cases h

theorem operand_size {ord : Option Nat} {m t : Machine ctx} {v : Bytes}
    (ok : (operand ord).run m = some (v,t)) : v.length ≤ 520 := by
  have resolve : (operand ord).run m =
      (codeByte.run m).bind (fun p => (source ord p.1).run p.2) := by
    simp only [operand,Source.load,operandInput,MemoryServices.operand_code,
      RestrictedC.operandProgram,RestrictedC.OperandStep.eval,StateT.bind,bind]
    cases codeByte.run m <;> rfl
  rw [resolve] at ok
  obtain ⟨⟨sel,u⟩,_,read⟩ := Option.bind_eq_some_iff.mp ok
  have same := (source ord sel).correct u
  rw [read,Option.map_some] at same
  exact source_value_size _ same.symm

end RegScript.CSource.Physical
