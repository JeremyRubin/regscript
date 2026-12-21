import RegScript.RV.Load.Fourth
import RegScript.RV.Load.Start

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

private def probed (s : Registers) (src inv off last x : Nat) :=
  put (put (put (put (put s 15 src) 14 inv) 13 off) 14 last) 16 x

private theorem nonempty (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 726 s =
      if s 13 = s 14 then execute a code k 127 s else execute a code k 727 s := by rfl

private theorem probe (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+6) 727 s =
      let src := a.plus (s 15) (s 14)
      let inv := a.xor (s 14) (2^64-1)
      let off := a.plus (s 13) inv
      let last := a.plus src off
      .read 1 (a.plus last 0) fun x =>
        let t := probed s src inv off last x
        if x = 0 then execute a code k 127 t else execute a code k 733 t := by rfl

private def ready (a : Alu) (s : Registers) (x bits : Nat) :=
  put (put (put s 14 x) 15 (a.plus 0 2)) 13 bits

private theorem install (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 733 s =
      (.write 8 (a.plus (s 12) 64) (s 15) <|
      .read 1 (a.plus (s 14) 0) fun x =>
        execute a code k 737 (ready a s x (a.left (s 13) 3))) := by rfl

/-- The optimized subtraction adds the complement of the third size.
It computes the last byte's offset, one less than the tail length. -/
private theorem offset {n len : Nat} (nonzero : 0 < len) (small : n+len < 2^64) :
    rv.plus (n+len) (rv.xor n (2^64-1)) = len-1 := by
  have inv : n ^^^ (2^64-1) = 2^64-1-n := by
    have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 64 n))
    simpa only [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64)] using eq
  change (n+len+(n ^^^ (2^64-1)))%2^64 = _
  rw [inv]
  omega

def fourthMemory (m : RAM) (lit src : Nat) (input : ByteArray) :=
  startMemory m (lit+48) src (startBits input)

def fourthValid (count : Nat) (input : ByteArray) : Prop :=
  ∃ bits, startBits input = some bits ∧ (3*zstdLiteralProgram.segment count < count ∨ bits = 0)

/-- At the last cursor the base still names stream three. The machine
computes the exact remaining extent from the third jump and tests the
marker before accessing the last stream's fields. -/
theorem drive_fourth {s : Registers} {lit ptr n count : Nat} {m : RAM} (k : Nat)
    (input : ByteArray) (total : s 10 = count) (segment : s 11 = zstdLiteralProgram.segment count)
    (record : s 12 = lit) (left : s 13 = n+input.size) (third : s 14 = n) (base : s 15 = ptr)
    (small : count < 2^31) (enough : 6 ≤ count) (room : lit+92 ≤ 2^64)
    (fits : ptr+n+input.size ≤ 2^64) (size : n+input.size ≤ 4000000)
    (separate : ptr+n+input.size ≤ lit ∨ lit+92 ≤ ptr+n)
    (data : PlainAt m (ptr+n) input 0 input.size) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+48) 726 s).drive m =
      (execute rv code j 128 t).drive (fourthMemory m lit (ptr+n) input) ∧
      (t 10 = 1 ↔ fourthValid count input) ∧ (t 10 = 0 ∨ t 10 = 1) ∧
      t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  have first := nonempty rv s (k+47)
  rw [left, third] at first
  by_cases empty : input.size = 0
  · have failed : startBits input = none := by
      have absent : input[input.size-1]? = none := getElem?_neg _ _ (by omega)
      simp [startBits, absent]
    refine ⟨k+46, put s 10 (rv.plus 0 0), by omega, ?_, ?_, .inl rfl, rfl, ?_⟩
    · rw [first, if_pos (by omega), reject_step, fourthMemory, failed, startMemory]
    · change (0 = 1 ↔ _)
      simp [fourthValid, failed]
    intro i hi
    exact if_neg (by unfold fixed at hi; omega)
  let src := ptr+n
  let off := input.size-1
  have lt : off < input.size := by unfold off; omega
  let x := input[off]
  have present : input[input.size-1]? = some x := getElem?_pos input off lt
  have addr : rv.plus (src+off) 0 = src+off := Nat.mod_eq_of_lt (by unfold src; omega)
  let u := probed s src (rv.xor n (2^64-1)) off (src+off) x.toNat
  have checked : (execute rv code (k+48) 726 s).drive m =
      (execute rv code (k+41) (if x.toNat = 0 then 127 else 733) u).drive m := by
    rw [first, if_neg (by omega), probe rv s (k+41), left, third, base,
      show rv.plus ptr n = src from Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [show rv.plus (n+input.size) (rv.xor n (2^64-1)) = off from offset (by omega) (by omega),
      show rv.plus src off = src+off from Nat.mod_eq_of_lt (by unfold src; omega), addr,
      Trace.drive, last_read data off lt]
    by_cases zero : x.toNat = 0
    · rw [if_pos zero, if_pos zero]
    · rw [if_neg zero, if_neg zero]
  have kept (i : Nat) (hi : fixed i) : u i = s i := by
    unfold fixed at hi
    simp only [u, probed, put, if_neg (show i ≠ 13 by omega), if_neg (show i ≠ 14 by omega),
      if_neg (show i ≠ 15 by omega), if_neg (show i ≠ 16 by omega)]
  by_cases zero : x = 0
  · have failed : startBits input = none := by simp [startBits, present, zero, guard, failure]
    refine ⟨k+40, put u 10 (rv.plus 0 0), by omega, ?_, ?_, .inl rfl, rfl, ?_⟩
    · rw [checked, if_pos (show x.toNat = 0 by rw [zero]; rfl),
        reject_step, fourthMemory, failed, startMemory]
    · change (0 = 1 ↔ _)
      simp [fourthValid, failed]
    intro i hi
    exact (if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (kept i hi)
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero (fun h => zero (UInt8.toNat_inj.mp h))
  have ok : startBits input = some (8*off+x.toNat.log2) := by
    simp [startBits, present, zero, guard, off]
  let written := storeLE m 8 (lit+64) src
  have reload : readLE written 1 (src+off) = x.toNat := by
    refine Eq.trans (read_same _ _ ?_) (last_read data off lt)
    intro p lo hi
    unfold src at lo hi
    exact store_outside _ _ _ _ _ (by omega)
  let v := ready rv u x.toNat (8*off)
  have placed : (execute rv code (k+41) 733 u).drive m =
      (execute rv code (k+37) 737 v).drive written := by
    rw [install rv u (k+37), show u 12 = lit from record, show u 15 = src from rfl,
      show u 14 = src+off from rfl, show u 13 = off from rfl,
      show rv.plus lit 64 = lit+64 from Nat.mod_eq_of_lt (by omega), addr,
      show rv.left off 3 = 8*off by
        change (off <<< 3)%2^64 = _
        rw [Nat.shiftLeft_eq]; omega,
      Trace.drive, Trace.drive]
    unfold written at reload
    rw [reload]
  obtain ⟨j, t, time, step, value, same⟩ :=
    fourth_marker.scan (s := v) (x := x.toNat) (k+8) rfl rfl pos x.toNat_lt
  have stable (i : Nat) (hi : i < 14) : t i = v i := same i (by omega) (by omega) (by omega)
  obtain ⟨w, finish, result, stack, preserve⟩ :=
    drive_fourth_check (s := t) (off := off) (j-8) written
      ((stable 10 (by decide)).trans total) ((stable 11 (by decide)).trans segment)
      ((stable 12 (by decide)).trans record) (stable 13 (by decide)) value small enough room
      (by omega) ((Nat.log2_lt (by omega : x.toNat ≠ 0)).mpr x.toNat_lt)
  rw [show j-8+8 = j by omega] at finish
  refine ⟨j-8, w, by omega, ?_, ?_, ?_, stack.trans (stable 2 (by decide)), ?_⟩
  · rw [checked, if_neg (Nat.ne_of_gt pos), placed, step, finish, fourthMemory, ok, startMemory]
  · simp only [result, fourthValid, ok, Option.some.injEq, exists_eq_left']
    split <;> simp_all only [iff_self, Nat.zero_ne_one]
  · rw [result]; split <;> simp
  intro i hi
  rw [preserve i hi, ← kept i hi]
  unfold fixed at hi
  rw [same i (by omega) (by omega) (by omega)]
  simp only [v, ready, put, if_neg (show i ≠ 13 by omega), if_neg (show i ≠ 14 by omega),
    if_neg (show i ≠ 15 by omega)]

end RegScript.RVReadLiterals
