import WalkExecAllPushSlot

/-! A non-overwriting copy establishes exactly the storage witness
  used by rs_source, for all three length layouts. The input is the
  borrowed value after the length store and before memmove. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp

variable {domain : Nat → Prop} {m a z : RAM} {machine out pool lengths arena first i p : Nat}
  {bank : ReleaseMachine.Bank} {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure SlotArea (domain : Nat → Prop) (machine out lengths arena i : Nat)
    (b : ReleaseDirectory.Bank) : Prop where
  room : slotPtr arena b i+b.stride < 2^64
  mapped : Mapped domain b.stride (slotPtr arena b i)
  output : slotPtr arena b i+b.stride ≤ out ∨ out+16 ≤ slotPtr arena b i
  clear : slotPtr arena b i+b.stride ≤ machine ∨ machine+360 ≤ slotPtr arena b i
  table : lengths ≠ 0 → lengths+2 * i+2 ≤ 2^64 ∧ Mapped domain 2 (lengths+2 * i)

private theorem moved {dest : Nat} (input : Borrow domain m p xs)
    (room : dest+xs.length < 2^64) (mapped : Mapped domain xs.length dest)
    (same : ∀ k, dest ≤ k → k < dest+xs.length →
      a k = Link.moveBytes m dest p xs.length k) :
    Borrow domain a dest xs := by
  refine ⟨room, mapped, ?_⟩
  intro j byte read
  have live := (List.getElem?_eq_some_iff.mp read).choose
  have eq := input.bytes _ _ read
  simp only [readLE, same _ (Nat.le_add_right _ j) (Nat.add_lt_add_left live _),
    Link.moveBytes.read j live] at eq ⊢
  exact eq

theorem Bank.insert (data : Bank domain m pool lengths arena bank b first)
    (valid : i < b.capacity) (accepts : Accepts lengths b xs.length)
    (space : SlotArea domain machine out lengths arena i b)
    (input : Borrow domain (lengthRAM z b lengths i (slotPtr arena b i) xs.length) p xs)
    (same : ∀ k, SlotByte b lengths arena i k →
      a k = copied z b lengths i (slotPtr arena b i) p xs.length k) :
    Stored domain a machine out lengths i (slotPtr arena b i) b xs := by
  let dest := slotPtr arena b i
  let ptr := payloadPtr b lengths dest
  have lo : dest ≤ ptr := by unfold ptr payloadPtr; split <;> omega
  have hi : ptr+xs.length ≤ dest+b.stride := data.slotBound accepts.1
  have room : dest+b.stride < 2^64 := space.room
  have bytes : Borrow domain a ptr xs :=
    moved input (by omega) (fun k l h => space.mapped k (by exact Nat.le_trans lo l)
      (Nat.lt_of_lt_of_le h hi)) (fun k l h => same k (.inl ⟨Nat.le_trans lo l, Nat.lt_of_lt_of_le h hi⟩))
  have away : ptr+xs.length ≤ out ∨ out+16 ≤ ptr := by
    have h := space.output
    change dest+b.stride ≤ out ∨ out+16 ≤ dest at h
    omega
  have clear : MeterClear machine ptr xs.length := by
    have h := space.clear
    change dest+b.stride ≤ machine ∨ machine+360 ≤ dest at h
    unfold MeterClear
    omega
  have read (variableSize : fixedWidth lengths b ≠ 1)
      (inside : ∀ k, header lengths i dest ≤ k → k < header lengths i dest+2 →
        SlotByte b lengths arena i k)
      (split : ptr+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ ptr) :
      readLE a 2 (header lengths i dest) = xs.length := by
    have width : b.width < 1024 := Nat.mod_lt _ (by decide)
    have := accepts.1
    refine (read_same _ _ (other := lengthRAM z b lengths i dest xs.length) ?_).trans ?_
    · intro k l h
      rw [same k (inside k l h)]
      exact if_neg (show ¬ (ptr ≤ k ∧ k < ptr+xs.length) by omega)
    rw [lengthRAM, if_neg variableSize]
    exact read_store _ _ _ _ (by omega)
  by_cases side : lengths = 0
  · by_cases fixed : b.stride = b.width
    · have id : ptr = dest := by simp [ptr, payloadPtr, fixed]
      rw [id] at bytes away clear
      exact .fixed side fixed (accepts.2 (by simp [fixedWidth, side, fixed])).symm bytes away clear
    have id : ptr = dest+2 := by simp [ptr, payloadPtr, side, fixed]
    rw [id] at bytes away clear
    have span := read (by simp [fixedWidth, side, fixed])
      (by rw [header, if_pos side]; intro k l h; left; change dest ≤ k ∧ k < dest+b.stride; omega)
      (by rw [header, if_pos side]; omega)
    rw [header, if_pos side] at span
    exact .prefixed side fixed (fun k l h => space.mapped k l
      (by change k < dest+2 at h; change k < dest+b.stride; omega)) span bytes away clear
  have id : ptr = dest := by simp [ptr, payloadPtr, side]
  rw [id] at bytes away clear
  have cap := Nat.mul_le_mul_right b.stride valid
  rw [Nat.succ_mul] at cap
  have split := data.side side
  have span := read (by simp [fixedWidth, side])
    (by rw [header, if_neg side]; exact fun _ l h => .inr ⟨side, l, h⟩)
    (by rw [header, if_neg side]; unfold dest slotPtr at id hi; omega)
  rw [header, if_neg side] at span
  exact .table side (space.table side).1 (space.table side).2 span bytes away clear

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
