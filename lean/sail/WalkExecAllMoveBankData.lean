import WalkExecBankSetup

/-! Any live bank byte survives arbitrary scratch writes. Consequently
  its source span cannot overlap the cell writer's spill frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp

variable {domain : Nat → Prop} {v t : Registers} {m a : RAM}
  {workspace width lengths arena id f row count first next : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank}
  {banks : List ReleaseMachine.Bank} {xs : List UInt8}

private theorem samePayload (before : SourceOp.Row domain m row arena b first count)
    (after : SourceOp.Row domain a row arena c next count)
    (same : ∀ i, row ≤ i → i < row+24 → a i = m i) :
    payloadPtr c lengths (slotPtr arena c (Deque.index next f c.capacity)) =
      payloadPtr b lengths (slotPtr arena b (Deque.index first f b.capacity)) := by
  have word (n : Nat) (small : n ≤ 20) : readLE a 4 (row+n) = readLE m 4 (row+n) :=
    read_same _ _ fun i lo hi => same i (by omega) (by omega)
  unfold payloadPtr slotPtr
  rw [← after.offset, ← after.capacity, ← after.width, ← after.stride, ← after.start,
    show readLE a 4 row = readLE m 4 row from word 0 (by decide),
    word 4 (by decide), word 8 (by decide), word 16 (by decide),
    word 20 (by decide), before.offset, before.capacity, before.start, before.width, before.stride]

/-- Retain the physical source slot after returning from rs_source.
    The logical element index is measured from the current front. -/
def BankPointer (domain : Nat → Prop) (v : Registers) (m : RAM) (lengths arena : Nat)
    (banks : List ReleaseMachine.Bank) (p : Nat) (xs : List UInt8) :=
  ∃ (id : Nat) (bank : ReleaseMachine.Bank) (f : Nat) (b : ReleaseDirectory.Bank) (first : Nat),
    banks[id]? = some bank ∧ bank.values[f]? = some xs ∧
    SourceOp.Row domain m (poolBase v+24 * id) arena b first bank.values.length ∧
    p = payloadPtr b lengths (slotPtr arena b (Deque.index first f b.capacity))

theorem BankPointer.original {p : Nat} {caller : Registers} {pc : Nat}
    (ptr : BankPointer domain v a lengths arena banks p xs)
    (view : MoveBanks domain v m workspace width lengths arena banks)
    (entry : DequeCaller domain v caller pc) (writes : RangeWrites v a m) :
    BankPointer domain v m lengths arena banks p xs := by
  obtain ⟨id, bank, f, b, first, item, live, row, rfl⟩ := ptr
  have := entry.low
  have := entry.high
  have := entry.top
  have := entry.machine
  let probe := put v 12 (v 2-16)
  have same := RangeWrites.refl v m
  have memory := view same.store same (t := probe) (by rfl) (by
    change v 2-writerDepth ≤ v 2-16 ∧ v 2-16+16 ≤ v 2
    omega)
  obtain ⟨c, start, data⟩ := memory.cells id bank item
  have := memory.bound
  have := (List.getElem?_eq_some_iff.mp item).choose
  refine ⟨id, bank, f, c, start, item, live, data.data, samePayload data.data row ?_⟩
  intro i lo hi
  unfold poolBase at lo hi
  exact writes i (by omega) (by omega) (by omega) (by omega)

/-- A live slot is fixed by the descriptors above the stack pointer.
    If its bytes met the scratch area, changing one of those bytes
    would produce two different reads of the same bank value. -/
theorem MoveBanks.away (view : MoveBanks domain v m workspace width lengths arena banks)
    (machine : t 10 = v 10) (scratch : v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2)
    (item : banks[id]? = some bank)
    (cells : Cells domain m (t 10) (t 12) (poolBase v+24 * id) arena lengths bank b first)
    (live : bank.values[f]? = some xs) (nonempty : xs.length ≠ 0) :
    let p := payloadPtr b lengths (slotPtr arena b (Deque.index first f b.capacity))
    p+xs.length ≤ v 2-execStackDepth ∨ v 2-736 ≤ p := by
  intro p
  apply Classical.byContradiction
  intro bad
  let j := v 2-execStackDepth-p
  have inside : j < xs.length := by unfold j; omega
  have low : v 2-execStackDepth ≤ p+j := by unfold j; omega
  have high : p+j < v 2-736 := by unfold j; omega
  let set (val : UInt8) : RAM := fun i => if i = p+j then val else m i
  have read (val : UInt8) : Borrow domain (set val) p xs := by
    have changes : StoreWrites v workspace width (set val) m :=
      fun i outside _ _ _ _ _ => if_neg (by omega)
    have memory := view changes (RangeWrites.refl v (set val)) machine scratch
    obtain ⟨c, next, updated⟩ := memory.cells id bank item
    have whereEq := samePayload (lengths := lengths) (f := f) cells.data updated.data
      (fun i lo _ => if_neg (by unfold poolBase at lo; omega))
    unfold p
    rw [← whereEq]
    exact (updated.values f xs live).span.1
  have eq := ((read 0).bytes _ _ (List.getElem?_eq_getElem inside)).trans
    ((read 1).bytes _ _ (List.getElem?_eq_getElem inside)).symm
  simp [readLE, set] at eq

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
