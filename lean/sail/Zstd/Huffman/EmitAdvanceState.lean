import Zstd.Huffman.EmitAdvanceCode

/-! The active stream index selects a 16-byte cursor. The remaining
    symbols and the remaining *bits* are independent quantities. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}

structure Descriptor (domain : Nat → Prop) (ptr : Nat) : Prop where
  fits : ptr+92 ≤ 2^64
  mapped : Mapped domain 92 ptr

theorem Descriptor.addr (h : Descriptor domain ptr) (k : Nat) (small : k < 92) :
    rv.plus ptr k = ptr+k := by
  have := h.fits
  exact Nat.mod_eq_of_lt (by omega)

theorem Descriptor.slot (h : Descriptor domain ptr) (k : Nat) (small : k+4 ≤ 92) :
    Mapped domain 4 (ptr+k) :=
  fun i lo hi => h.mapped i (by omega) (by omega)

structure Cursor (domain : Nat → Prop) (m : RAM) (ptr idx total segment available left : Nat) :
    Prop extends Descriptor domain ptr where
  index : readLE m 4 (ptr+80) = idx
  count : readLE m 4 (ptr+12) = total
  length : readLE m 4 (ptr+84) = segment
  capacity : readLE m 4 (ptr+88) = available
  residual : readLE m 4 (ptr+16 * idx+24) = left
  valid : idx < 4
  bound : total < 2^31
  size : segment < 2^31
  symbols : available ≤ total
  small : left < 2^30

def takeRAM (m : RAM) (ptr total available n : Nat) :=
  storeLE (storeLE m 4 (ptr+88) (available-n)) 4 (ptr+12) (total-n)

def advanceRAM (m : RAM) (ptr idx total segment available : Nat) :=
  if available = 0 then
    storeLE (storeLE m 4 (ptr+80) (idx+1)) 4 (ptr+88) (min segment total)
  else m

theorem Cursor.take (h : Cursor domain m ptr idx total segment available left)
    (ok : n ≤ available) :
    Cursor domain (takeRAM m ptr total available n) ptr idx (total-n) segment (available-n) left := by
  have := h.valid
  have := h.bound
  have := h.symbols
  have same (i : Nat) (low : i < ptr+12 ∨ ptr+16 ≤ i) (high : i < ptr+88) :
      takeRAM m ptr total available n i = m i := by
    rw [takeRAM,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  refine ⟨h.toDescriptor,?_,read_store _ _ _ _ (by omega),?_,?_,?_,
    h.valid,by omega,h.size,by omega,h.small⟩
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans h.index
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans h.length
  · exact (read_same _ _ fun i lo hi => store_outside _ 4 (ptr+12) (total-n) i (by omega)).trans
      (read_store _ _ _ _ (by omega))
  exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans h.residual

theorem Cursor.after (h : Cursor domain m ptr idx total segment available left) {next : Nat}
    (bound : next ≤ left) (value : readLE a 4 (ptr+16 * idx+24) = next)
    (same : ∀ i, ptr ≤ i → i < ptr+92 →
      (i < ptr+16 * idx+24 ∨ ptr+16 * idx+28 ≤ i) → a i = m i) :
    Cursor domain a ptr idx total segment available next := by
  have := h.valid
  have := h.small
  refine ⟨h.toDescriptor,?_,?_,?_,?_,value,h.valid,h.bound,h.size,h.symbols,by omega⟩
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans h.index
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans h.count
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans h.length
  exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans h.capacity

def AdvanceKept (u v : Registers) :=
  ∀ i, i ∉ [5,8,16,17,20] → v i = u i

theorem AdvanceKept.trans (p : AdvanceKept u v) (q : AdvanceKept v r) :
    AdvanceKept u r := fun i free => (q i free).trans (p i free)

def SelectKept (u v : Registers) :=
  ∀ i, i ∉ [5,16,17] → v i = u i

theorem SelectKept.trans (p : SelectKept u v) (q : SelectKept v r) :
    SelectKept u r := fun i free => (q i free).trans (p i free)

theorem SelectKept.advance (p : SelectKept u v) : AdvanceKept u v := by
  intro i free
  simp at free
  exact p i (by simp [free])

structure Advanced (u v : Registers) (total segment available : Nat) : Prop where
  same : AdvanceKept u v
  remain : v 8 = u 8-u 15
  avail : v 17 = if available = 0 then min segment total else available
  flag : v 20 = 1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
