import RegScript.RV.Load.Reject
import RegScript.RVZstdLog

namespace RegScript.RVReadLiterals
open RV64 RVZstd

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-- The optimized marker scan writes the byte and two scratch registers.
The final byte register contains the same log8 as standalone start_bits. -/
private def scanned (x u v : Nat) (a : Alu) (s : Registers) :=
  let s := put s u (a.right (s x) 1)
  let s := put s v 0x55555000
  let s := put s x (a.join (s x) (s u))
  let s := put s u (a.plus (s v) 0x555)
  let s := put s v (a.right (s x) 2)
  let s := put s x (a.join (s x) (s v))
  let s := put s v (a.right (s x) 4)
  let s := put s x (a.join (s x) (s v))
  let s := put s x (a.xor (s x) (2^64-1))
  let s := put s v (a.right (s x) 1)
  let s := put s u (a.mask (s v) (s u))
  let s := put s v 0x33333000
  let s := put s v (a.plus (s v) 0x333)
  let s := put s x (a.minus (s x) (s u))
  let s := put s u (a.mask (s x) (s v))
  let s := put s x (a.right (s x) 2)
  let s := put s x (a.mask (s x) (s v))
  let s := put s v 0xf0f1000
  let s := put s x (a.plus (s u) (s x))
  let s := put s u (a.right (s x) 4)
  let s := put s x (a.plus (s x) (s u))
  let s := put s u 0x1010000
  let s := put s v (a.plus (s v) (2^64-0xf1))
  let s := put s x (a.mask (s x) (s v))
  let s := put s u (a.plus (s u) 0x101)
  let s := put s x (a.mul (s x) (s u))
  let s := put s x (a.shift (s x) 0x18)
  put s x (a.xor (s x) 0x1f)

private theorem scan_same (byte tmp aux : Nat) (a : Alu) (s : Registers) (i : Nat)
    (x : i ≠ byte) (y : i ≠ tmp) (z : i ≠ aux) : scanned byte tmp aux a s i = s i := by
  simp only [scanned, put, if_neg x, if_neg y, if_neg z]

/-- The compiler inlines the same marker scan five times, with
different register assignments and branch targets. Each site checks
the byte-one branch and all 28 instructions of the long path. -/
structure MarkerAt (pc body done byte two tmp aux : Nat) : Prop where
  choose : ∀ (a : Alu) (s : Registers) (k : Nat),
    execute a code (k+3) pc s =
      if s byte ≥ s two then execute a code (k+2) body s
      else execute a code k done (put s byte (a.plus 0 0))
  long : ∀ (a : Alu) (s : Registers) (k : Nat),
    execute a code (k+28) body s = execute a code k done (scanned byte tmp aux a s)
  value : ∀ (a : Alu) (s : Registers),
    scanned byte tmp aux a s byte = log8 a (s byte)

private theorem single_marker : MarkerAt 198 305 333 11 12 12 14 :=
  by constructor <;> intros <;> rfl

theorem first_marker : MarkerAt 183 397 425 5 6 6 7 :=
  by constructor <;> intros <;> rfl

theorem second_marker : MarkerAt 444 648 676 5 7 6 7 :=
  by constructor <;> intros <;> rfl

theorem third_marker : MarkerAt 693 696 724 17 5 5 6 :=
  by constructor <;> intros <;> rfl

theorem fourth_marker : MarkerAt 737 740 768 14 15 15 16 :=
  by constructor <;> intros <;> rfl

private theorem store (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 333 s =
      let bits := a.plus (s 11) (s 10)
      .write 4 (a.plus (s 13) 24) (a.low bits)
        (execute a code k 128 (put (put s 10 bits) 10 (a.plus 0 1))) := by rfl

theorem MarkerAt.scan {pc body done b n u v : Nat} (site : MarkerAt pc body done b n u v)
    {s : Registers} {x : Nat} (k : Nat) (byte : s b = x) (two : s n = 2)
    (positive : 0 < x) (fits : x < 256) :
    ∃ j t, k ≤ j ∧ execute rv code (k+29) pc s = execute rv code j done t ∧
      t b = x.log2 ∧ ∀ i, i ≠ b → i ≠ u → i ≠ v → t i = s i := by
  have step := site.choose rv s (k+26)
  rw [byte, two] at step
  by_cases large : x ≥ 2
  · rw [if_pos large, site.long] at step
    exact ⟨k, scanned b u v rv s, Nat.le_refl _, step, by rw [site.value, byte, log8_eq positive fits],
      scan_same b u v rv s⟩
  · rw [if_neg large] at step
    refine ⟨k+26, put s b (rv.plus 0 0), by omega, step, ?_, fun _ h _ _ => if_neg h⟩
    rw [show x = 1 by omega, put, if_pos rfl]
    rfl

/-- A nonzero last byte contributes its highest set bit index. Byte one
takes the short branch and contributes zero. -/
theorem drive_marker {s : Registers} {off x lit : Nat} (k : Nat) (m : RAM)
    (offset : s 10 = 8*off) (byte : s 11 = x) (two : s 12 = 2) (record : s 13 = lit)
    (positive : 0 < x) (fits : x < 256) (small : off < 4000000) (room : lit+92 ≤ 2^64) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+33) 198 s).drive m =
      (execute rv code j 128 t).drive (storeLE m 4 (lit+24) (8*off+x.log2)) ∧
      t 10 = 1 ∧ t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  obtain ⟨j, u, time, step, value, same⟩ := single_marker.scan (k+4) byte two positive fits
  have top : x.log2 < 8 := (Nat.log2_lt (by omega : x ≠ 0)).mpr fits
  have bits : rv.plus x.log2 (8*off) = 8*off+x.log2 :=
    (Nat.mod_eq_of_lt (by omega : x.log2+8*off < 2^64)).trans (Nat.add_comm ..)
  refine ⟨j-4, put (put u 10 (8*off+x.log2)) 10 (rv.plus 0 1), by omega, ?_, rfl,
    same 2 (by decide) (by decide) (by decide), ?_⟩
  · have endStep := store rv u (j-4)
    rw [show j-4+4 = j by omega, value, (same 10 (by decide) (by decide) (by decide)).trans offset,
      (same 13 (by decide) (by decide) (by decide)).trans record, bits,
      show rv.plus lit 24 = lit+24 from Nat.mod_eq_of_lt (by omega)] at endStep
    dsimp only at endStep
    rw [step, endStep, show rv.low (8*off+x.log2) = 8*off+x.log2 from
      Nat.mod_eq_of_lt (by omega : 8*off+x.log2 < 2^32), Trace.drive]
  intro i hi
  unfold fixed at hi
  simp only [put, if_neg (show i ≠ 10 by omega), same i (by omega) (by omega) (by omega)]

end RegScript.RVReadLiterals
