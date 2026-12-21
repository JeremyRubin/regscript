import RegScript.BankBorrows

namespace RegScript.CSource.DeclaredBanks
open BankStorage CellWrite BankMemmove

private theorem address_eq (m : Arena) (d : Descriptor) (i : Nat) :
    (borrowAt m d i).address =
      slotBase d.offset d.shape.stride (Deque.index d.first i d.shape.capacity) + payloadStart d.shape := by
  by_cases fixed : d.shape.stride = d.shape.width <;> simp [borrowAt,payloadStart,fixed,DeclaredBanks.codec_eq, DeclaredBanks.format]

theorem borrow_snapshot (m : BankMemmove.Memory) (origin : Pointer) (b : Borrow) :
    readBytes m (origin.add b.address) b.len = b.bytes (arena m origin) := by
  apply List.ext_getElem
  · simp [readBytes,Borrow.bytes]
  · intro i h _
    simp [readBytes,Borrow.bytes,arena,Pointer.add,Nat.add_assoc]

theorem borrow_safe (t : Table) (origin : Pointer) (srcId dstId i dest : Nat) (src dst : Descriptor)
    (valid : t.valid) (sf : t.banks[srcId]? = some src) (df : t.banks[dstId]? = some dst)
    (live : i < src.count) (within : dest < dst.shape.capacity) (var : dst.shape.isVariable = true) :
    let span := borrowAt t.arena src i
    Safe (origin.add span.address) span.len (origin.add (slotBase dst.offset dst.shape.stride dest)) := by
  have sm := List.mem_iff_getElem?.mpr ⟨srcId,sf⟩
  obtain ⟨bounds,sane⟩ := valid.1 src sm
  let idx := Deque.index src.first i src.shape.capacity
  have active : i < (src.resident t.arena).count := live
  have inView : i < ((src.ring t.arena).view src.shape).length := by
    simpa [Descriptor.ring,Descriptor.resident,Resident.view] using live
  have accepted := sane _ (List.getElem_mem (l := (src.ring t.arena).view src.shape) inView)
  simp only [get_view,Shape.accepts,Bool.and_eq_true,decide_eq_true_eq] at accepted
  have bound : (borrowAt t.arena src i).len ≤ src.shape.width := by
    have bytes := congrArg List.length (borrowAt_bytes t.arena src i)
    rw [at_eq sane active] at bytes
    simp only [Borrow.bytes,List.length_ofFn] at bytes
    exact Nat.le_trans (Nat.le_of_eq bytes) accepted.1
  have idxBound : idx < src.shape.capacity :=
    Deque.index_lt bounds.1 (Nat.le_trans (Nat.le_of_lt live) bounds.2.1)
  dsimp only
  rw [address_eq]
  have assoc : origin.add (slotBase src.offset src.shape.stride idx + payloadStart src.shape) =
      (origin.add (slotBase src.offset src.shape.stride idx)).add (payloadStart src.shape) := by
    simp [Pointer.add,Nat.add_assoc]
  rw [assoc]
  by_cases same : srcId = dstId
  · subst srcId
    have h := Option.some.inj (sf.symm.trans df)
    subst dst
    exact same_bank_safe _ _ _ _ _ _ bound var
  · obtain ⟨si,ss⟩ := List.getElem_of_getElem? sf
    obtain ⟨di,dd⟩ := List.getElem_of_getElem? df
    have sep := valid.2.1 srcId dstId si di same
    rw [ss,dd] at sep
    exact different_bank_safe _ _ _ _ _ _ sep idxBound within var bound

/-- Supply the memmove precondition from the actual table lookup and live
source slot. The abstract write receives the bytes of the original slot
even if a full ring overwrites its own oldest source value. -/
theorem borrow_copy (m : BankMemmove.Memory) (origin : Pointer) (t : Table)
    (srcId dstId i : Nat) (src dst : Descriptor) (valid : t.valid) (backed : arena m origin = t.arena)
    (sf : t.banks[srcId]? = some src) (df : t.banks[dstId]? = some dst) (live : i < src.count)
    (fits : (borrowAt t.arena src i).len ≤ dst.shape.width) :
    let idx := Deque.index dst.first dst.count dst.shape.capacity
    let slot := slotBase dst.offset dst.shape.stride idx
    let v := borrowAt t.arena src i
    arena (copy m (origin.add slot) dst.shape (origin.add v.address) v.len) origin =
      replaceSlot t.arena dst.offset dst.shape.stride idx
        (put dst.shape (project t.arena dst.offset dst.shape.stride idx) (v.bytes t.arena)) := by
  let idx := Deque.index dst.first dst.count dst.shape.capacity
  have ⟨bounds,_⟩ := valid.1 dst (List.mem_iff_getElem?.mpr ⟨dstId,df⟩)
  have within : idx < dst.shape.capacity := Deque.index_lt bounds.1 bounds.2.1
  have good := borrow_safe t origin srcId dstId i idx src dst valid sf df live within
  dsimp only at good ⊢
  rw [copy_eq _ _ _ _ _ _ _ fits good, borrow_snapshot, backed]

end RegScript.CSource.DeclaredBanks
