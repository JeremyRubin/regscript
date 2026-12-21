import RegScript.RV.Copy.Region
import RegScript.RVZstdBits

/-! Words 69 through 106 read the next Huffman window without modifying
RAM. Word 114 applies the padding shift to the value left in x30. -/
namespace RegScript.RVCopyLiterals
open RV64 Zstd RestrictedC

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def Kept (s t : Registers) : Prop :=
  ∀ i, i ∉ [18,19,20,21,28,29,30,31] → t i = s i

private theorem Kept.refl (s : Registers) : Kept s s := fun _ _ => rfl

private theorem Kept.write {s t : Registers} {d v : Nat} (keep : Kept s t)
    (scratch : d ∈ [18,19,20,21,28,29,30,31]) : Kept s (put t d v) := by
  intro i stable
  rw [put, if_neg (fun e : i = d => stable (e.symm ▸ scratch)), keep i stable]

private theorem Kept.trans {s t u : Registers} (a : Kept s t) (b : Kept t u) :
    Kept s u := fun i stable => (b i stable).trans (a i stable)

private theorem start_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+3) 69 s =
      let rounded := m.addWord (s 7) 7
      let t := put (put s 28 rounded) 29 (m.shift rounded 3)
      if s 13 ≥ rounded then region m exit k 97 t else region m exit k 72 t := by rfl

private theorem short_start (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+4) 97 s =
      let t := put s 30 (m.plus 0 0)
      if s 28 < s 16 then region m exit (k+2) 107 t else
      .read 8 (m.plus (s 5) 16) fun base =>
        region m exit k 101 (put (put t 28 base) 29 (m.plus base (s 29))) := by rfl

private def nextByte (m : Alu) (s : Registers) (b : Nat) :=
  let hi := m.left b 56
  let lo := m.right (s 30) 8
  let t := put (put (put s 31 b) 30 lo) 31 hi
  put (put t 28 (m.plus (s 28) 1)) 30 (m.join hi lo)

private theorem byte_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+6) 101 s =
      .read 1 (m.plus (s 28) 0) fun b =>
        let t := nextByte m s b
        if m.plus (s 28) 1 ≠ s 29 then region m exit k 101 t
        else region m exit k 107 t := by rfl

private def wideRegs (m : Alu) (s : Registers) (base a b c d e f g h : Nat) :=
  let t := put (put s 28 base) 28 (m.plus base (s 29))
  let t := put (put (put (put t 29 a) 30 b) 31 c) 18 d
  let t := put (put (put (put t 19 e) 20 f) 21 g) 28 h
  let t := put (put t 30 (m.left b 8)) 18 (m.left d 24)
  let t := put (put t 31 (m.left c 16)) 28 (m.left h 56)
  let t := put (put (put t 21 (m.left g 48)) 20 (m.left f 40)) 19 (m.left e 32)
  let ab := m.join (m.left b 8) a
  let cd := m.join (m.left c 16) (m.left d 24)
  let ef := m.join (m.left e 32) (m.left f 40)
  let t := put (put (put t 29 ab) 30 cd) 31 ef
  let lo := m.join ab cd
  let mid := m.join ef (m.left g 48)
  let t := put (put (put t 29 lo) 30 mid) 29 (m.join lo mid)
  put t 30 (RVZstd.assemble m a b c d e f g h)

private theorem wide_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+25) 72 s =
      .read 8 (m.plus (s 5) 16) fun base =>
        let stop := m.plus base (s 29)
        .read 1 (m.plus stop (2^64-8)) fun a =>
        .read 1 (m.plus stop (2^64-7)) fun b =>
        .read 1 (m.plus stop (2^64-6)) fun c =>
        .read 1 (m.plus stop (2^64-5)) fun d =>
        .read 1 (m.plus stop (2^64-4)) fun e =>
        .read 1 (m.plus stop (2^64-3)) fun f =>
        .read 1 (m.plus stop (2^64-2)) fun g =>
        .read 1 (m.plus stop (2^64-1)) fun h =>
          region m exit k 107 (wideRegs m s base a b c d e f g h) := by rfl

private theorem input_byte {mem : RAM} {input : ByteArray} {base i : Nat}
    (data : ∀ j < input.size, (mem (base+j)).toNat = byteAt input j) (hi : i < input.size) :
    readLE mem 1 (base+i) = byteAt input i := by
  simp [readLE, data _ hi]

private theorem short_loop {s : Registers} {mem : RAM} {input : ByteArray}
    {base n i remain : Nat} (k : Nat) (room : base+n ≤ 2^64) (enough : n ≤ input.size)
    (data : ∀ j < input.size, (mem (base+j)).toNat = byteAt input j)
    (total : i+remain = n) (nonempty : 0 < remain)
    (cursor : s 28 = base+i) (stop : s 29 = add base n)
    (word : s 30 = lookProgram.short (byteAt input) i) :
    ∃ t, (region rv exit (k+6*remain) 101 s).drive mem = (region rv exit k 107 t).drive mem ∧
      t 30 = lookProgram.short (byteAt input) n ∧ Kept s t := by
  induction remain generalizing s i with
  | zero => omega
  | succ count ih =>
    have addr : rv.plus (s 28) 0 = base+i := by
      rw [cursor]
      exact Nat.mod_eq_of_lt (by omega : base+i+0 < 2^64)
    let u := nextByte rv s (byteAt input i)
    have keep : Kept s u := by
      unfold u nextByte
      repeat first | exact .refl _ | refine Kept.write ?_ (by decide)
    have value : u 30 = lookProgram.short (byteAt input) (i+1) := by
      change slli (byteAt input i) 56 ||| (s 30 >>> 8) = _
      rw [word, RVZstd.byte_shift _ _ (by decide), Nat.or_comm]
      rfl
    rw [Nat.mul_succ, ← Nat.add_assoc, byte_step exit, addr, Trace.drive, input_byte data (by omega)]
    by_cases last : count = 0
    · have done : rv.plus (s 28) 1 = s 29 := by
        change add (s 28) 1 = _
        rw [cursor, stop, show n = i+1 by omega, add, add, Nat.add_assoc]
      simp only [if_neg (fun ne : rv.plus (s 28) 1 ≠ s 29 => ne done), last, Nat.mul_zero, Nat.add_zero]
      exact ⟨u, rfl, (show i+1 = n by omega) ▸ value, keep⟩
    · have next : rv.plus (s 28) 1 = base+(i+1) := by
        rw [cursor, ← Nat.add_assoc]
        exact Nat.mod_eq_of_lt (by omega)
      have more : rv.plus (s 28) 1 ≠ s 29 := by rw [next, stop]; unfold add; omega
      simp only [if_pos more]
      obtain ⟨t, run, result, fixed⟩ :=
        ih (s := u) (i := i+1) (by omega) (by omega) next stop value
      exact ⟨t, run, result, keep.trans fixed⟩

private theorem wide_load {s : Registers} {mem : RAM} {input : ByteArray}
    {ptr base n : Nat} (k : Nat) (room : base+n ≤ 2^64) (enough : n ≤ input.size)
    (data : ∀ i < input.size, (mem (base+i)).toNat = byteAt input i)
    (addr : rv.plus (s 5) 16 = ptr+16) (address : readLE mem 8 (ptr+16) = base)
    (wide : 8 ≤ n) (count : s 29 = n) :
    ∃ t, (region rv exit (k+25) 72 s).drive mem = (region rv exit k 107 t).drive mem ∧
      t 30 = little input (n-8) 4 ||| (little input (n-8+4) 4 <<< 32) ∧ Kept s t := by
  have fetch (i : Nat) (small : i < 8) :
      readLE mem 1 (rv.plus (rv.plus base n) (2^64-(8-i))) = byteAt input (n-8+i) := by
    have loc : add (add base n) (2^64-(8-i)) = base+(n-8+i) := by unfold add; omega
    rw [show rv.plus = add by rfl, loc]
    exact input_byte data (by omega)
  rw [wide_step exit, addr, count, Trace.drive, address]
  dsimp only
  rw [Trace.drive, fetch 0 (by decide), Trace.drive, fetch 1 (by decide),
    Trace.drive, fetch 2 (by decide), Trace.drive, fetch 3 (by decide),
    Trace.drive, fetch 4 (by decide), Trace.drive, fetch 5 (by decide),
    Trace.drive, fetch 6 (by decide), Trace.drive, fetch 7 (by decide)]
  refine ⟨_, rfl, RVZstd.assemble_eq input _, ?_⟩
  unfold wideRegs
  repeat first | exact .refl _ | refine Kept.write ?_ (by decide)

private theorem short_load {s : Registers} {mem : RAM} {input : ByteArray}
    {ptr base n : Nat} (k : Nat) (room : base+n ≤ 2^64) (enough : n ≤ input.size)
    (data : ∀ i < input.size, (mem (base+i)).toNat = byteAt input i)
    (addr : rv.plus (s 5) 16 = ptr+16) (address : readLE mem 8 (ptr+16) = base)
    (tiny : n < 8) (go : s 28 ≥ s 16 ↔ n > 0) (count : s 29 = n) :
    ∃ j t, k ≤ j ∧ (region rv exit (k+46) 97 s).drive mem = (region rv exit j 107 t).drive mem ∧
      t 30 = lookProgram.short (byteAt input) n ∧ Kept s t := by
  rw [short_start exit rv s (k+42)]
  dsimp only
  have keep := (Kept.refl s).write (d := 30) (v := rv.plus 0 0) (by decide)
  by_cases empty : n = 0
  · rw [if_pos (by omega : s 28 < s 16), empty]
    exact ⟨k+44, _, by omega, rfl, rfl, keep⟩
  rw [if_neg (by omega : ¬s 28 < s 16), addr, Trace.drive, address, count]
  let u := put (put (put s 30 (rv.plus 0 0)) 28 base) 29 (rv.plus base n)
  have kept : Kept s u := (keep.write (by decide)).write (by decide)
  obtain ⟨t, run, word, stable⟩ := short_loop exit (s := u) (i := 0) (remain := n)
    (k+42-6*n) room enough data (by omega) (by omega) rfl rfl rfl
  rw [show k+42-6*n+6*n = k+42 by omega] at run
  exact ⟨_, _, by omega, run, word, kept.trans stable⟩

private def window (input : ByteArray) (n : Nat) :=
  if n ≥ 8 then little input (n-8) 4 ||| (little input (n-8+4) 4 <<< 32)
  else lookProgram.short (byteAt input) n

private theorem read_window {s : Registers} {mem : RAM} {ptr base left : Nat}
    (k : Nat) (input : ByteArray) (pos : s 5 = ptr) (bits : s 7 = sx 32 left)
    (small : s 13 = 63) (width : s 16 = 8)
    (record : ptr+24 ≤ 2^64) (buffer : base+input.size ≤ 2^64)
    (backed : left ≤ 8*input.size) (fits : left+7 < 2^32)
    (address : readLE mem 8 (ptr+16) = base)
    (data : ∀ i < input.size, (mem (base+i)).toNat = byteAt input i) :
    ∃ j t, k ≤ j ∧ (region rv exit (k+49) 69 s).drive mem = (region rv exit j 107 t).drive mem ∧
      t 30 = window input ((left+7)/8) ∧ Kept s t := by
  let n := (left+7)/8
  let u := put (put s 28 (sx 32 (left+7))) 29 n
  have keep : Kept s u := ((Kept.refl s).write (by decide)).write (by decide)
  have addr : rv.plus (u 5) 16 = ptr+16 := by
    change rv.plus (s 5) 16 = _
    rw [pos]
    exact Nat.mod_eq_of_lt (by omega)
  have room : base+n ≤ 2^64 := by omega
  have enough : n ≤ input.size := by omega
  obtain ⟨rounded, count, test, go⟩ := RVZstd.rounded fits
  rw [start_step exit rv s (k+46), bits, small]
  simp only [show rv.addWord = addw by rfl, show rv.shift = srlw by rfl,
    rounded, count, test]
  by_cases tiny : n < 8
  · rw [if_pos tiny, window, if_neg (by omega : ¬n ≥ 8)]
    have more : u 28 ≥ u 16 ↔ n > 0 := by
      change sx 32 (left+7) ≥ s 16 ↔ _
      rw [width]
      exact go
    obtain ⟨j, t, fuel, run, value, stable⟩ :=
      short_load exit k room enough data addr address tiny more rfl
    exact ⟨j, t, fuel, run, value, keep.trans stable⟩
  · rw [if_neg tiny, window, if_pos (by omega : n ≥ 8)]
    obtain ⟨t, run, value, stable⟩ :=
      wide_load exit (k+21) room enough data addr address (by omega) rfl
    exact ⟨k+21, t, by omega, run, value, keep.trans stable⟩

/-- Reach the chunk setup at word 107. The stream length remains in
x7 and the unaligned window in x30. Applying the next padding shift
gives the decoder's lookahead, including for an empty stream. -/
theorem drive_look {s : Registers} {mem : RAM} {ptr base left : Nat}
    (k : Nat) (input : ByteArray) (pos : s 5 = ptr) (bits : s 7 = sx 32 left)
    (small : s 13 = 63) (width : s 16 = 8)
    (record : ptr+24 ≤ 2^64) (buffer : base+input.size ≤ 2^64)
    (backed : left ≤ 8*input.size) (fits : left+7 < 2^32)
    (address : readLE mem 8 (ptr+16) = base)
    (data : ∀ i < input.size, (mem (base+i)).toNat = byteAt input i) :
    ∃ j t, k ≤ j ∧ (region rv exit (k+49) 69 s).drive mem = (region rv exit j 107 t).drive mem ∧
      rv.left (t 30) (rv.mask (rv.subWord 0 (t 7)) 7 % 64) = look input left ∧
      ∀ i, i ∉ [18,19,20,21,28,29,30,31] → t i = s i := by
  obtain ⟨j, t, fuel, run, value, kept⟩ :=
    read_window exit k input pos bits small width record buffer backed fits address data
  refine ⟨j, t, fuel, run, ?_, kept⟩
  rw [value, kept 7 (by decide), bits]
  exact Trace.ret.inj (RVZstd.align_eq fits (window input ((left+7)/8)))

end RegScript.RVCopyLiterals
