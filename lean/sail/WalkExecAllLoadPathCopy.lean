import WalkExecAllLoadPathModel

/-! A contiguous path copy installs the same payload at each live
  physical slot as copying the corresponding sibling separately.
  A zero-length copy installs no slot and preserves the old bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.LoadPath

variable {p : Extensions.TxGet.AuthenticatedPath} {ptr i : Nat} {xs : Bytes}
  {d : ReleaseDirectory.Bank}

def BankChanges.path (p : Extensions.TxGet.AuthenticatedPath) : BankChanges :=
  fun i xs => p.siblings[i]? = some xs

theorem BankIndices.path (old : List Bytes) (first : Nat)
    (valid : shape d) (p : Extensions.TxGet.AuthenticatedPath) :
    0 < d.capacity ∧ p.siblings.length ≤ d.capacity ∧
    BankIndices old p.siblings first 0 d.capacity (.path p) := by
  have := valid.2.2
  have := p.depth
  refine ⟨by omega, by omega, ?_⟩
  intro i xs found
  have := (List.getElem?_eq_some_iff.mp found).choose
  have index : Deque.index 0 i d.capacity = i := by unfold Deque.index; split <;> omega
  exact .inl (by rw [index]; exact found)

private theorem path_slice {values : List Bytes} (fixed : ∀ x ∈ values, x.length = 32)
    (found : values[i]? = some xs) : (values.flatten.drop (32 * i)).take 32 = xs := by
  induction values generalizing i with
  | nil => simp at found
  | cons x tail ih =>
    rw [List.forall_mem_cons] at fixed
    rw [List.flatten_cons]
    cases i with
    | zero =>
      cases found
      rw [Nat.mul_zero, List.drop_zero, ← fixed.1, List.take_left]
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← fixed.1, List.drop_left, fixed.1]
      exact ih fixed.2 found

private theorem inSlot {j : Nat} (valid : shape d) :
    PushOp.SlotByte d 0 storage i j ↔
      storage+d.offset+32 * i ≤ j ∧ j < storage+d.offset+32 * i+32 := by
  simp [PushOp.SlotByte, SourceOp.slotPtr, valid.2.1, Nat.mul_comm i]

theorem installSiblings
    (valid : shape d)
    (source : SourceOp.Borrow e.domain m ptr p.siblings.flatten)
    (changed : BankChanges.path p i xs) :
    i < d.capacity ∧ PushOp.Accepts 0 d xs.length ∧
    ∃ z q, let dest := SourceOp.slotPtr storage d i
           SourceOp.Borrow e.domain (PushOp.lengthRAM z d 0 i dest xs.length) q xs ∧
           ∀ j, PushOp.SlotByte d 0 storage i j →
             Link.moveBytes m (storage+d.offset) ptr p.siblings.flatten.length j =
               PushOp.copied z d 0 i dest q xs.length j := by
  have found : p.siblings[i]? = some xs := changed
  have := (List.getElem?_eq_some_iff.mp found).choose
  have := p.depth
  have := valid.2.2
  have size := p.width xs (List.mem_of_getElem? found)
  have bytes := (Extensions.TapPath.copy_bound p).1
  have fixed : PushOp.fixedWidth 0 d = 1 := by simp [PushOp.fixedWidth, valid.1, valid.2.1]
  have atSlot : SourceOp.payloadPtr d 0 (SourceOp.slotPtr storage d i) =
      storage+d.offset+32 * i := by
    simp [SourceOp.payloadPtr, SourceOp.slotPtr, valid.1, valid.2.1, Nat.mul_comm i]
  refine ⟨by omega, by rw [PushOp.Accepts, size, valid.1]; exact ⟨by decide, fun _ => rfl⟩,
    m, ptr+32 * i, ?_, ?_⟩
  · have sliced := (source.drop (n := 32 * i) (by omega)).take 32
    rw [path_slice p.width found] at sliced
    rw [PushOp.lengthRAM, if_pos fixed]
    exact sliced
  intro j inside
  rw [inSlot valid] at inside
  rw [PushOp.copied, PushOp.lengthRAM, if_pos fixed, atSlot, Link.moveBytes, Link.moveBytes,
    if_pos (by omega), if_pos (by omega)]
  congr 1
  omega

theorem siblingOutside {j : Nat} (valid : shape d)
    (clear : ∀ i xs, BankChanges.path p i xs → ¬ PushOp.SlotByte d 0 storage i j) :
    Link.moveBytes m (storage+d.offset) ptr p.siblings.flatten.length j = m j := by
  have := (Extensions.TapPath.copy_bound p).1
  let i := (j-(storage+d.offset))/32
  rw [Link.moveBytes]
  refine if_neg ?_
  intro hit
  have index : i < p.siblings.length := by unfold i; omega
  apply clear i _ (List.getElem?_eq_getElem index)
  rw [inSlot valid]
  unfold i
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
