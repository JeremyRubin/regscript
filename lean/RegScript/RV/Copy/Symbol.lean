import RegScript.RV.Copy.Region
import RegScript.ZstdNativeEntropy

namespace RegScript.RVCopyLiterals
open RV64 Zstd RestrictedC

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private def entryAddress (m : Alu) (s : Registers) (log work : Nat) :=
  let shift := m.subWord (s 14) (m.signed 32 log)
  let index := m.right (s 7) (shift % 64)
  m.plus (m.plus (m.plus work (s 15)) (m.left index 1)) 1024

private def symbolRegs (m : Alu) (s : Registers) (log work entry : Nat) :=
  let t := put (put s 31 (m.signed 32 log)) 18 work
  let shift := m.subWord (s 14) (m.signed 32 log)
  let base := m.plus work (s 15)
  let t := put (put t 31 shift) 18 base
  let index := m.right (s 7) (shift % 64)
  let t := put (put t 31 index) 31 (m.left index 1)
  let t := put (put t 31 (m.plus base (m.left index 1))) 31 entry
  let t := put (put t 18 (m.right entry 8)) 19 (m.mask entry 255)
  let t := put (put t 12 (m.plus (s 12) 1)) 7 (m.left (s 7) (entry % 64))
  put t 29 (m.addWord (s 29) (m.mask entry 255))

private theorem symbol_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+15) 120 s =
      .read 4 (m.plus (s 11) 8) fun log =>
      .read 8 (m.plus (s 11) 0) fun work =>
      .read 2 (entryAddress m s log work) fun entry =>
      .write 1 (m.plus (s 12) 0) (m.byte (m.right entry 8)) <|
        let t := symbolRegs m s log work entry
        if m.plus (s 12) 1 ≠ s 30 then region m exit k 120 t
        else region m exit k 135 t := by rfl

/-- The little-endian halfword stores the bit width below the symbol. -/
def packed (c : Code) := c.bits.toNat + 256*c.symbol.toNat

theorem unpack (c : Code) (width : c.bits.toNat ≤ 11) :
    rv.byte (rv.right (packed c) 8) = c.symbol.toNat ∧
      rv.mask (packed c) 255 = c.bits.toNat ∧ packed c % 64 = c.bits.toNat := by
  have := c.symbol.toNat_lt
  change ((packed c >>> 8) % 256 = _) ∧ (packed c &&& 255 = _) ∧ _
  rw [Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2^8-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold packed
  omega

theorem index_bound (word used : Nat) {log : Nat} (short : log ≤ 11) :
    copyProgram.index word used log < 2^log := by
  change slli word used >>> (64-log) < 2^log
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem entry_address {s : Registers} {word used work log : Nat}
    (current : s 7 = slli word used) (bits : s 14 = 64) (offset : s 15 = 4096)
    (positive : 0 < log) (short : log ≤ 11) (space : work+9216 ≤ 2^64) :
    entryAddress rv s log work = work+5120+2*copyProgram.index word used log := by
  have shift : rv.subWord 64 (rv.signed 32 log) % 64 = 64-log := by
    change subw 64 (sx 32 log) % 64 = _
    rw [sx, if_pos (by omega), subw, sx, if_pos (by omega)]
    omega
  have hi : copyProgram.index word used log < 2048 :=
    Nat.lt_of_lt_of_le (index_bound word used short)
      (Nat.pow_le_pow_right (n := 2) (by decide) short)
  simp only [entryAddress, current, bits, offset, shift]
  change add (add (add work 4096) (slli (copyProgram.index word used log) 1)) 1024 = _
  rw [slli, Nat.shiftLeft_eq]
  unfold add
  omega

theorem shift_more (word used width : Nat) :
    slli (slli word used) width = slli word (used+width) := by
  rw [slli, slli, slli, Nat.shiftLeft_add, Nat.shiftLeft_eq _ width, Nat.mod_mul_mod]
  rw [Nat.shiftLeft_eq _ width]

theorem packed_word (c : Code) :
    (huffmanProgram.pack c.symbol c.bits).toNat = packed c := by
  change ((c.symbol.toUInt16 <<< (8 : UInt16)) ||| c.bits.toUInt16).toNat = _
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  change ((c.symbol.toNat <<< 8) % 2^16 ||| c.bits.toNat) = _
  have fits := c.symbol.toNat_lt
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) c.bits.toNat_lt, Nat.shiftLeft_eq, packed]
  omega

private theorem prepared (runs : List (Nat × Code)) (i : Nat) :
    prepareTable runs i = (expand runs)[i]? := by
  simp only [prepareTable, expand, List.getElem?_toArray]
  induction runs generalizing i with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨n, c⟩ := head
    simp only [List.flatMap_cons, List.getElem?_append, List.length_replicate,
      List.getElem?_replicate]
    split
    · rw [Option.map_some]
      apply congrArg some
      let e := huffmanProgram.pack c.symbol c.bits
      have bytes : e.toNat = packed c := packed_word c
      have hi := c.symbol.toNat_lt
      have lo := c.bits.toNat_lt
      change (⟨(e >>> 8).toUInt8, (e &&& 255).toUInt8⟩ : Code) = ⟨c.symbol, c.bits⟩
      rw [Code.mk.injEq, ← UInt8.toNat_inj, ← UInt8.toNat_inj, UInt16.toNat_toUInt8,
        UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_and, bytes]
      change ((packed c >>> 8) % 2^8 = _) ∧ (packed c &&& (2^8-1)) % 2^8 = _
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, packed]
      omega
    · exact ih _

/-- Each populated table cell contains exactly the halfword used by
the literal decoder's canonical lookup. -/
def TableAt (mem : RAM) (work : Nat) (tree : Huffman) : Prop :=
  ∀ i c, (expand tree.runs)[i]? = some c →
    readLE mem 2 (work+5120+2*i) = packed c

theorem TableAt.lookup {mem : RAM} {work : Nat} {tree : Huffman}
    (stored : TableAt mem work tree) (filled : Filled tree) (word used : Nat) :
    let i := copyProgram.index word used tree.log
    0 < tree.log ∧ tree.log ≤ 11 ∧
      ∃ c, prepareTable tree.runs i = some c ∧ 0 < c.bits.toNat ∧ c.bits.toNat ≤ 11 ∧
        readLE mem 2 (work+5120+2*i) = packed c := by
  intro i
  obtain ⟨symbol, bits, _, positive, width, found⟩ :=
    filled.2.2 i (index_bound word used filled.1)
  have limit := filled.1
  have cast : bits.toUInt8.toNat = bits := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [prepared]
  refine ⟨by omega, limit, _, found, ?_, ?_, stored i _ found⟩
  · exact cast.symm ▸ positive
  · exact cast.symm ▸ Nat.le_trans width limit

/-- Words 120 to 134 reload the table metadata and consume one symbol.
The shift uses the packed entry directly. RV64 keeps only its low six
bits, which equal the width for every well-formed code. -/
theorem drive_symbol {s : Registers} {mem : RAM} {f work dst stop word used log : Nat}
    (k : Nat) (c : Code)
    (frame : s 11 = f) (target : s 12 = dst) (limit : s 30 = stop)
    (current : s 7 = slli word used) (debit : s 29 = used)
    (bits : s 14 = 64) (offset : s 15 = 4096)
    (backed : f+12 ≤ 2^64) (space : work+9216 ≤ 2^64)
    (room : dst < stop) (fits : stop < 2^64)
    (positive : 0 < log) (short : log ≤ 11)
    (prior : used ≤ 55) (width : c.bits.toNat ≤ 11)
    (logAt : readLE mem 4 (f+8) = log) (workAt : readLE mem 8 f = work)
    (entry : readLE mem 2 (work+5120+2*copyProgram.index word used log) = packed c) :
    ∃ t, (region rv exit (k+15) 120 s).drive mem =
        (region rv exit k (if dst+1 ≠ stop then 120 else 135) t).drive
          (storeLE mem 1 dst c.symbol.toNat) ∧
      t 7 = slli word (used+c.bits.toNat) ∧ t 12 = dst+1 ∧ t 29 = used+c.bits.toNat ∧
      ∀ i, i ∉ [7,12,18,19,29,31] → t i = s i := by
  have logAddr : rv.plus (s 11) 8 = f+8 := by
    change add (s 11) 8 = _
    unfold add
    omega
  have workAddr : rv.plus (s 11) 0 = f := by
    change add (s 11) 0 = _
    unfold add
    omega
  have storeAddr : rv.plus (s 12) 0 = dst := by
    change add (s 12) 0 = _
    unfold add
    omega
  have next : rv.plus (s 12) 1 = dst+1 := by
    change add (s 12) 1 = _
    unfold add
    omega
  have addr := entry_address current bits offset positive short space
  obtain ⟨symbol, mask, shift⟩ := unpack c width
  refine ⟨symbolRegs rv s log work (packed c), ?_, ?_, next, ?_, ?_⟩
  · rw [symbol_step exit]
    simp only [Trace.drive, logAddr, logAt, workAddr, workAt, addr, entry,
      storeAddr, symbol, next, limit]
    split <;> rfl
  · change rv.left (s 7) (packed c % 64) = _
    rw [current, shift]
    exact shift_more ..
  · change rv.addWord (s 29) (rv.mask (packed c) 255) = _
    rw [debit, mask]
    change addw used c.bits.toNat = _
    rw [addw, sx, if_pos (by omega)]
    omega
  · intro i stable
    simp at stable
    simp [symbolRegs, put, stable.1, stable.2.1, stable.2.2.1, stable.2.2.2.1,
      stable.2.2.2.2.1, stable.2.2.2.2.2]

end RegScript.RVCopyLiterals
