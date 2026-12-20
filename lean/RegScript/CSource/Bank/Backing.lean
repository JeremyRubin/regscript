import RegScript.CSource.Bank.Extent
import RegScript.CSource.Bank.Span

namespace RegScript.CSource.DeclaredBanks
open BankStorage

/-- Convert the selected descriptor to the arguments of the C address
calculation. Its 32-bit product names the full slot in the arena, even
when a write wraps past the last physical slot. -/
theorem slot_backed {t : Table} {bytes : Nat} {d : Descriptor} {forward : Nat}
    (valid : t.valid) (fits : t.fits bytes) (bound : bytes ≤ 520000)
    (member : d ∈ t.banks) (live : forward ≤ d.shape.capacity) :
    let i := Deque.indexCode.eval d.first.toUInt32 forward.toUInt32 d.shape.capacity.toUInt32
    let start := slotCode.eval d.offset.toUInt32.toNat d.shape.stride.toUInt32.toNat i.toNat
    start = d.offset.toUInt32.toNat + (i * d.shape.stride.toUInt32).toNat ∧
    start = slotBase d.offset d.shape.stride (Deque.index d.first forward d.shape.capacity) ∧
      d.offset ≤ start ∧ start + d.shape.stride ≤ bytes := by
  obtain ⟨positive,extent⟩ := fits d member
  have cap := valid.2.2 d member
  have first : d.first < d.shape.capacity := (valid.1 d member).1.1
  have width := (valid.1 d member).1.2.2
  have stride : d.shape.stride ≤ 522 := by unfold Shape.stride; split <;> omega
  unfold Descriptor.endPos at extent
  have offset := UInt32.toNat_ofNat_of_lt' (show d.offset < 2^32 by omega)
  have capacity := UInt32.toNat_ofNat_of_lt' (show d.shape.capacity < 2^32 by omega)
  have index := UInt32.toNat_ofNat_of_lt' (show d.first < 2^32 by omega)
  have step := UInt32.toNat_ofNat_of_lt' (show d.shape.stride < 2^32 by omega)
  have pos := UInt32.toNat_ofNat_of_lt' (show forward < 2^32 by omega)
  have span := BankAddress.slot_span d.offset.toUInt32 d.first.toUInt32 forward.toUInt32
    d.shape.capacity.toUInt32 d.shape.stride.toUInt32 (by rwa [step])
    (by rwa [UInt32.lt_iff_toNat_lt,index,capacity])
    (by rwa [UInt32.le_iff_toNat_le,pos,capacity])
    (by rw [offset,capacity,step]; omega)
  dsimp only at span ⊢
  simp only [offset,capacity,step,index,pos] at span ⊢
  exact ⟨span.1,span.2.1,span.2.2.1,Nat.le_trans span.2.2.2 extent⟩

/-- A borrow records the length now. For variable slots, the two
length bytes and the entire saved payload fit before the slot end. -/
theorem borrow_backed {t : Table} {bytes : Nat} {d : Descriptor} {forward : Nat}
    (valid : t.valid) (fits : t.fits bytes) (bound : bytes ≤ 520000)
    (member : d ∈ t.banks) (live : forward < d.count) :
    let part := borrowAt t.arena d forward
    let start := slotBase d.offset d.shape.stride (Deque.index d.first forward d.shape.capacity)
    d.offset ≤ start ∧ part.address = start + (if d.shape.isVariable then 2 else 0) ∧
      part.len ≤ d.shape.width ∧ part.address + part.len ≤ start + d.shape.stride ∧
      start + d.shape.stride ≤ bytes := by
  obtain ⟨good,sane⟩ := valid.1 d member
  have used : d.count ≤ d.shape.capacity := good.2.1
  obtain ⟨_,eq,lo,hi⟩ := slot_backed valid fits bound member (Nat.le_trans (Nat.le_of_lt live) used)
  rw [eq] at lo hi
  have hit : (d.ring t.arena).atForward d.shape forward ∈ (d.ring t.arena).view d.shape := by
    have lt : forward < ((d.ring t.arena).view d.shape).length := by
      rw [length_view]
      exact live
    simpa only [get_view] using List.getElem_mem (l := (d.ring t.arena).view d.shape) lt
  have len : (borrowAt t.arena d forward).len ≤ d.shape.width := by
    have accept := sane _ hit
    have size := of_decide_eq_true (Bool.and_eq_true_iff.mp accept).1
    have saved := congrArg List.length (borrowAt_bytes t.arena d forward)
    rw [at_eq sane live] at saved
    simp only [Borrow.bytes,List.length_ofFn] at saved
    rw [saved]
    exact size
  have addr : (borrowAt t.arena d forward).address =
      slotBase d.offset d.shape.stride (Deque.index d.first forward d.shape.capacity) +
        (if d.shape.isVariable then 2 else 0) := by
    cases v : d.shape.isVariable <;> simp [borrowAt,Shape.stride,v]
  refine ⟨lo,addr,len,?_,hi⟩
  rw [addr]
  have width : d.shape.stride = d.shape.width + (if d.shape.isVariable then 2 else 0) := rfl
  omega

/-- Every span placed in the parts array fits the original arena.
This also covers an empty payload at the very end of an allocation. -/
theorem capture_backed {t next : Table} {bytes id n : Nat} {parts : List Borrow}
    (valid : t.valid) (fits : t.fits bytes) (bound : bytes ≤ 520000)
    (ok : t.capture id n = some (parts,next)) :
    ∀ part ∈ parts, part.address + part.len ≤ bytes := by
  simp only [Table.capture,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,selected,_,test,eq⟩ := ok
  cases eq
  have enough : n ≤ d.count := by
    by_cases h : n ≤ d.count
    · exact h
    simp [guard,h,failure] at test
  intro part mem
  unfold captureGroup at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  have live : d.count - n + i.val < d.count := by omega
  obtain ⟨_,_,_,le,hi⟩ := borrow_backed valid fits bound
    (List.mem_iff_getElem?.mpr ⟨id,selected⟩) live
  exact Nat.le_trans le hi

end RegScript.CSource.DeclaredBanks
