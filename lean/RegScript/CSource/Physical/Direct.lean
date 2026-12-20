import RegScript.CSource.Physical.Footprint
import RegScript.BankBorrowWrite

namespace RegScript.CSource.ResidentRegisters
open CellWrite DeclaredBanks BankStorage

/-- Compare the destination block for the original pointer and a
snapshot. Source and destination may overlap. The two length stores
must leave the original source readable until memmove begins. -/
private theorem copy_input (m : Memory Unit) (src dst p : Pointer) (s : Shape) (n : Nat)
    (size : n ≤ s.width) (safe : s.isVariable = true → BankMemmove.Safe src n dst)
    (same : p.block = dst.block) :
    let v := readBytes m.byte src n
    let tmp : Pointer := ⟨dst.block+1,0⟩
    BankMemmove.copy m.byte dst s src n p =
      BankMemmove.copy (argumentMemory m tmp.block v).byte dst s tmp v.length p := by
  intro v tmp
  let base : Pointer := ⟨dst.block,0⟩
  let a := argumentMemory m tmp.block v
  have start : base.add (slotBase dst.offset s.stride 0) = dst := by
    simp [base,Pointer.add,slotBase]
  have atP : base.add p.offset = p := by simp [base,Pointer.add,← same]
  have initial : BankMemmove.arena a.byte base = BankMemmove.arena m.byte base := by
    funext k
    simp [BankMemmove.arena,a,argumentMemory,tmp,base,Pointer.add]
  have len : v.length = n := by simp [v,readBytes]
  have direct := BankMemmove.copy_eq m.byte base src dst.offset 0 s n size (by rw [start]; exact safe)
  have staged := BankMemmove.copy_eq a.byte base tmp dst.offset 0 s v.length (by rwa [len])
    (fun _ => BankMemmove.separate_allocation _ _ _ (by rw [start]; simp [tmp]))
  dsimp only at direct staged
  have input : readBytes a.byte tmp v.length = v := argument_bytes _ _ _
  rw [start] at direct
  rw [start,initial,input] at staged
  have eq := congrFun (direct.trans staged.symm) p.offset
  simpa only [BankMemmove.arena,atP] using eq

variable {bankBytes : Nat} {t : Table} {d : Descriptor} {forward : Nat}

theorem File.store_pointer (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (member : d ∈ t.banks)
    (live : forward ≤ d.shape.capacity) (src : Pointer) (n : Nat) (size : n ≤ d.shape.width)
    (safe : d.shape.isVariable = true →
      BankMemmove.Safe src n ((b.origin.add (4*b.slots)).add (slotStart d forward))) :
    let m := f.shared b bankBytes t.arena
    let dst := (b.origin.add (4*b.slots)).add (slotStart d forward)
    let v := readBytes m.byte src n
    BankMemmove.copy m.byte dst d.shape src n =
      (f.shared b bankBytes (f.store b bankBytes t.arena d forward v)).byte := by
  intro m dst v
  have len : v.length = n := by simp [v,readBytes]
  have staged := f.store_shared b valid fits bound member live
    (show v.length ≤ d.shape.width by rwa [len])
  funext p
  by_cases same : p.block = b.origin.block
  · have first := copy_input m src dst p d.shape n size safe same
    have last := congrFun staged p
    dsimp only at first last
    have eq := first.trans last
    simpa [argumentMemory,same] using eq
  · rw [BankMemmove.other_block_unchanged m.byte dst src p d.shape n same]
    simp [m,File.shared,same]

/-- A live source can belong to the destination bank, including
the very slot that will be replaced when the ring is full. -/
theorem File.store_bank (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {src : Descriptor} {srcId dstId pos : Nat} (fromBank : t.banks[srcId]? = some src)
    (toBank : t.banks[dstId]? = some d) (live : pos < src.count)
    (within : forward ≤ d.shape.capacity)
    (size : (borrowAt t.arena src pos).len ≤ d.shape.width) :
    let m := f.shared b bankBytes t.arena
    let origin := b.origin.add (4*b.slots)
    let p := slot m b src pos
    let v := (src.resident t.arena).at src.offset src.shape pos
    (bankSpan b p).valid m ∧
      BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape (origin.add p.address) p.len =
        (f.shared b bankBytes (f.store b bankBytes t.arena d forward v)).byte := by
  intro m origin p v
  have sm := List.mem_iff_getElem?.mpr ⟨srcId,fromBank⟩
  have dm := List.mem_iff_getElem?.mpr ⟨dstId,toBank⟩
  have span := slot_span (b := b) f valid fits bound sm live
  have addr : p = borrowAt t.arena src pos := slot_eq f valid fits bound sm live
  have index := Deque.index_lt (valid.1 d dm).1.1 within
  have safe (var : d.shape.isVariable = true) :
      BankMemmove.Safe (origin.add p.address) p.len (origin.add (slotStart d forward)) := by
    have start : slotStart d forward =
        slotBase d.offset d.shape.stride (Deque.index d.first forward d.shape.capacity) :=
      (slot_backed valid fits bound dm within).2.1
    rw [addr,start]
    exact borrow_safe t origin _ _ _ _ src d valid fromBank toBank live index var
  have read : readBytes m.byte (origin.add p.address) p.len = v := span.2.2
  refine ⟨span.2.1,?_⟩
  rw [← read]
  exact f.store_pointer b valid fits bound dm within _ _ (by rwa [addr]) safe

end RegScript.CSource.ResidentRegisters
