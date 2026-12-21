import RegScript.RV.Load.Header
import RegScript.LiteralPrograms

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

private theorem flat (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 23 s =
      let flag := a.mask (s 14) 4
      let t := put s 14 flag
      if flag = 0 then execute a code (k+3) 27 t else
        let x := a.plus (s 8) 3
        execute a code (k+1) 27 (put (put t 8 x) 5 (a.right x 1)) := by rfl

private theorem check_flat (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 27 s =
      if s 17 < s 5 then execute a code k 127 s else execute a code k 28 s := by rfl

private theorem coded (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 39 s =
      let flag := a.ltU (s 8) 1
      let x := a.plus (s 8) flag
      let width := a.plus x 2
      let t := put (put (put s 14 flag) 14 x) 7 width
      if s 17 < width then execute a code k 127 t else execute a code k 43 t := by rfl

/-- Both dispatch arms check the complete header width before consuming
any input. A short header jumps to the common rejection epilogue. -/
theorem drive_width (r : Registers) (src byte k : Nat) (valid : byte < 256) :
    let format := byte/4%4
    let kind := byte%4
    let s := prepared r src byte kind format
    let width := if 1 < kind then zstdLiteralProgram.compressedBytes format
      else zstdLiteralProgram.rawBytes format
    ∃ j t, k ≤ j ∧
      execute rv code (k+5) (if 1 < kind then 39 else 23) s =
        execute rv code j (if r 17 < width then 127 else if 1 < kind then 43 else 28) t ∧
      t (if 1 < kind then 7 else 5) = width ∧ (1 < kind → t 8 = format) ∧
      ∀ i, i ≠ 5 → i ≠ 7 → i ≠ 8 → i ≠ 14 → t i = s i := by
  intro format kind s width
  have bounded : format < 4 := Nat.mod_lt _ (by decide)
  have fmt : s 8 = format := rfl
  have count : s 17 = r 17 := rfl
  by_cases compressed : 1 < kind
  · rw [if_pos compressed, coded rv s (k+1), fmt, count]
    have size : rv.plus (rv.plus format (rv.ltU format 1)) 2 = width := by
      unfold width
      rw [if_pos compressed]
      obtain e | e | e | e : format = 0 ∨ format = 1 ∨ format = 2 ∨ format = 3 := by omega
      all_goals rw [e]; rfl
    dsimp only
    rw [size]
    refine ⟨k+1, put (put (put s 14 (rv.ltU format 1)) 14 (rv.plus format (rv.ltU format 1))) 7 width,
      by omega, ?_, ?_, fun _ => rfl, ?_⟩
    · rw [if_pos compressed]
      split <;> rfl
    · rw [if_pos compressed]; rfl
    · intro i _ a _ b
      simp only [put, if_neg a, if_neg b]
  · simp only [if_neg compressed]
    rw [flat, show s 14 = byte from rfl, fmt]
    have mask : rv.mask byte 4 = 0 ↔ format &&& 1 = 0 := by
      have all : ∀ b : Fin 256, b.val &&& 4 = 0 ↔ (b.val/4%4) &&& 1 = 0 := by decide +kernel
      exact all ⟨byte, valid⟩
    have size : width = if format &&& 1 = 0 then 1 else (format+3)/2 := by
      unfold width
      rw [if_neg compressed]
      rfl
    by_cases short : rv.mask byte 4 = 0
    · rw [if_pos short, check_flat rv _ (k+2), size, if_pos (mask.mp short)]
      refine ⟨k+2, put s 14 (rv.mask byte 4), by omega, ?_, rfl, fun h => (compressed h).elim, ?_⟩
      · change (if r 17 < 1 then _ else _) = _
        split <;> rfl
      · exact fun i _ _ _ other => if_neg other
    · rw [if_neg short, size, if_neg (mt mask.mpr short)]
      dsimp only
      have scale : rv.right (rv.plus format 3) 1 = (format+3)/2 := by
        change ((format+3)%2^64) >>> 1 = _
        rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
      rw [scale, check_flat]
      refine ⟨k, put (put (put s 14 (rv.mask byte 4)) 8 (rv.plus format 3)) 5 ((format+3)/2),
        Nat.le_refl _, ?_, rfl, fun h => (compressed h).elim, ?_⟩
      · change (if r 17 < (format+3)/2 then _ else _) = _
        split <;> rfl
      · intro i a _ b c
        simp only [put, if_neg a, if_neg b, if_neg c]

def fixed (i : Nat) := i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 27 ∨ 31 < i

/-- At the linked entry, the only writes before the width check
are the stack saves and the literal kind. No pointer has advanced. -/
theorem drive_checked_header {r : Registers} {m : RAM} {f n src : Nat} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640)
    (record : r 11+16 ≤ 2^64) (lit : r 13+12 ≤ 2^64)
    (length : readLE m 8 (r 11+8) = n) (positive : 0 < n)
    (pointer : readLE m 8 (r 11) = src)
    (stable : r 11+16 ≤ f ∨ f+640 ≤ r 11)
    (backed : src < f ∨ f+640 ≤ src) :
    let byte := (m src).toNat
    let kind := byte%4
    let format := byte/4%4
    let saved := applyStores (Spill.saves r f spills) m
    let width := if 1 < kind then zstdLiteralProgram.compressedBytes format
      else zstdLiteralProgram.rawBytes format
    ∃ j t, k ≤ j ∧
      (linked readLiteralsBytes (k+28) r).drive m =
        (execute rv code j (if n < width then 127 else if 1 < kind then 43 else 28) t).drive
          (storeLE saved 4 (r 13+8) kind) ∧
      t (if 1 < kind then 7 else 5) = width ∧
      t 2 = f ∧ t 11 = r 11 ∧ t 12 = r 12 ∧ t 13 = r 13 ∧
      t 15 = kind ∧ t 16 = src ∧ t 17 = n ∧ t 10 = r 10 ∧
      (1 < kind → t 8 = format) ∧ ∀ i, fixed i → t i = r i := by
  intro byte kind format saved width
  obtain ⟨j, t, budget, step, size, fmt, same⟩ :=
    drive_width (put (put r 17 n) 2 f) src byte k (m src).toNat_lt
  refine ⟨j, t, budget, ?_, size, ?_⟩
  · rw [drive_header (k+5) room stack record lit length positive pointer stable backed, step]
    rfl
  · repeat' apply And.intro
    all_goals first | exact fmt | exact same _ (by decide) (by decide) (by decide) (by decide) | skip
    intro i hi
    unfold fixed at hi
    rw [same i (by omega) (by omega) (by omega) (by omega)]
    simp only [prepared, put, if_neg (show i ≠ 15 by omega), if_neg (show i ≠ 8 by omega),
      if_neg (show i ≠ 5 by omega), if_neg (show i ≠ 14 by omega), if_neg (show i ≠ 16 by omega),
      if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 17 by omega)]

end RegScript.RVReadLiterals
