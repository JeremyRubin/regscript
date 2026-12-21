import RegScript.RV.Load.Count

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

private def baseRegs (a : Alu) (s : Registers) (next left x y z : Nat) :=
  let t := put (put (put (put (put s 14 next) 17 left) 5 y) 6 x) 28 z
  let hi := a.left y 8
  let lo := a.join hi x
  let u := put (put (put t 5 hi) 5 lo) 29 (a.plus 0 2)
  let top := a.left z 16
  put (put (put u 28 top) 5 (a.join lo top)) 6 (a.left (s 7) 2)

private theorem first_three (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+13) 43 s =
      let next := a.plus (s 16) (s 7)
      let left := a.minus (s 17) (s 7)
      .write 8 (a.plus (s 11) 0) next <|
      .write 8 (a.plus (s 11) 8) left <|
      .read 1 (a.plus (s 16) 1) fun y =>
      .read 1 (a.plus (s 16) 0) fun x =>
      .read 1 (a.plus (s 16) 2) fun z =>
        execute a code k 56 (baseRegs a s next left x y z) := by rfl

private theorem fourth (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 56 s =
      if s 8 < s 29 then execute a code (k+3) 60 s else
      .read 1 (a.plus (s 16) 3) fun w =>
        let hi := a.left w 24
        execute a code k 60 (put (put (put s 28 w) 28 hi) 5 (a.join hi (s 5))) := by rfl

private def sized (a : Alu) (s : Registers) :=
  put (put (put s 28 (a.addWord (s 7) 0)) 29 (a.plus 0 5)) 7 (a.plus (s 6) (2^64-2))

private theorem fifth (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+7) 60 s =
      let t := sized a s
      if a.addWord (s 7) 0 ≠ a.plus 0 5 then execute a code (k+3) 67 t else
      .read 1 (a.plus (s 16) 4) fun w =>
        let hi := a.left w 32
        execute a code k 67 (put (put (put t 16 w) 16 hi) 5 (a.join hi (s 5))) := by rfl

private theorem extend {m : RAM} {src : Nat} (n : Nat) (small : n ≤ 4) :
    rv.join (rv.left (readLE m 1 (src+n)) (8*n)) (readLE m n src) =
      readLE m (n+1) src := by
  have hi := read_fits m 1 (src+n)
  have lo := read_fits m n src
  obtain rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  all_goals
    rw [shift_join (by omega) (by omega)]
    simp only [readLE, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
    omega

private theorem low_word (m : RAM) (src : Nat) :
    rv.join (rv.join (rv.left (readLE m 1 (src+1)) 8) (readLE m 1 src))
      (rv.left (readLE m 1 (src+2)) 16) = readLE m 3 src := by
  rw [extend 1 (by decide)]
  change _ ||| _ = _
  rw [Nat.or_comm]
  exact extend 2 (by decide)

private theorem wide_word {s : Registers} {src format bytes : Nat} (k : Nat) (m : RAM)
    (source : s 16 = src) (fmt : s 8 = format) (two : s 29 = 2)
    (word : s 5 = readLE m 3 src) (limit : format < 4)
    (width : bytes = zstdLiteralProgram.compressedBytes format)
    (room : src+bytes < 2^64) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+4) 56 s).drive m =
      (execute rv code j 60 t).drive m ∧
      t 5 = readLE m (min bytes 4) src ∧ ∀ i, i ≠ 5 → i ≠ 28 → t i = s i := by
  change bytes = (if format < 2 then 3 else format+2) at width
  by_cases short : format < 2
  · rw [if_pos short] at width
    refine ⟨k+3, s, by omega, ?_, by rw [width]; exact word, fun _ _ _ => rfl⟩
    rw [fourth, fmt, two, if_pos short]
  rw [if_neg short] at width
  refine ⟨k, put (put (put s 28 (readLE m 1 (src+3))) 28 (rv.left (readLE m 1 (src+3)) 24))
      5 (readLE m 4 src), Nat.le_refl _, ?_, ?_, ?_⟩
  · rw [fourth, fmt, two, if_neg short, source,
      show rv.plus src 3 = src+3 from Nat.mod_eq_of_lt (by omega), Trace.drive]
    dsimp only
    rw [word, extend 3 (by decide)]
  · rw [Nat.min_eq_right (by omega : 4 ≤ bytes)]
    rfl
  · intro i a b
    simp only [put, if_neg a, if_neg b]

private theorem sext6 : ∀ i : Fin 6, rv.addWord i 0 = i.val := by decide +kernel

private theorem bits6 : ∀ i : Fin 6, 3 ≤ i.val → rv.plus (4*i.val) (2^64-2) = 4*i.val-2 := by decide +kernel

private theorem bits_eq {s : Registers} {bytes : Nat}
    (scale : s 6 = 4*bytes) (bounds : 3 ≤ bytes ∧ bytes ≤ 5) :
    sized rv s 7 = 4*bytes-2 := by
  have get (a : Alu) : sized a s 7 = a.plus (s 6) (2^64-2) := rfl
  exact (get rv).trans ((congrArg (fun x => rv.plus x (2^64-2)) scale).trans
    (bits6 ⟨bytes, by omega⟩ bounds.1))

private theorem sized_same (v : Alu) (s : Registers) (i : Nat) (a : i ≠ 7)
    (b : i ≠ 28) (c : i ≠ 29) : sized v s i = s i := by
  simp only [sized, put, if_neg a, if_neg b, if_neg c]

private theorem last_byte {s u : Registers} {src bytes : Nat} (k : Nat) (m : RAM)
    (word : s 5 = readLE m (min bytes 4) src) (bounds : 3 ≤ bytes ∧ bytes ≤ 5)
    (room : src+bytes < 2^64)
    (bits : u 7 = 4*bytes-2) (same : ∀ i, i ≠ 7 → i ≠ 28 → i ≠ 29 → u i = s i)
    (start : Trace)
    (step : start = if bytes ≠ 5 then execute rv code (k+3) 67 u else
      .read 1 (rv.plus src 4) fun w =>
        let hi := rv.left w 32
        execute rv code k 67 (put (put (put u 16 w) 16 hi) 5 (rv.join hi (s 5)))) :
    ∃ j t, k ≤ j ∧ start.drive m =
      (execute rv code j 67 t).drive m ∧
      t 5 = readLE m bytes src ∧ t 7 = 4*bytes-2 ∧
      ∀ i, i ≠ 5 → i ≠ 7 → i ≠ 16 → i ≠ 28 → i ≠ 29 → t i = s i := by
  by_cases last : bytes = 5
  · refine ⟨k, put (put (put u 16 (readLE m 1 (src+4))) 16
      (rv.left (readLE m 1 (src+4)) 32)) 5 (readLE m 5 src), Nat.le_refl _, ?_, ?_, bits, ?_⟩
    · rw [if_neg (fun h => h last)] at step
      rw [step,
        show rv.plus src 4 = src+4 from Nat.mod_eq_of_lt (by omega), Trace.drive]
      dsimp only
      rw [word, Nat.min_eq_right (by omega : 4 ≤ bytes), extend 4 (by decide)]
    · exact congrArg (fun n => readLE m n src) last.symm
    intro i a b c d e
    simp only [put, if_neg a, if_neg c, same i b d e]
  · rw [Nat.min_eq_left (by omega : bytes ≤ 4)] at word
    refine ⟨k+3, u, by omega, ?_, (same 5 (by decide) (by decide) (by decide)).trans word,
      bits, fun i _ b _ d e => same i b d e⟩
    rw [if_pos last] at step
    exact congrArg (fun tr : Trace => tr.drive m) step

private theorem full_word {s : Registers} {src bytes : Nat} (k : Nat) (m : RAM)
    (source : s 16 = src) (size : s 7 = bytes) (scale : s 6 = 4*bytes)
    (word : s 5 = readLE m (min bytes 4) src) (bounds : 3 ≤ bytes ∧ bytes ≤ 5)
    (room : src+bytes < 2^64) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+7) 60 s).drive m =
      (execute rv code j 67 t).drive m ∧
      t 5 = readLE m bytes src ∧ t 7 = 4*bytes-2 ∧
      ∀ i, i ≠ 5 → i ≠ 7 → i ≠ 16 → i ≠ 28 → i ≠ 29 → t i = s i := by
  have sext : rv.addWord bytes 0 = bytes := sext6 ⟨bytes, by omega⟩
  refine last_byte k m word bounds room (bits_eq scale bounds) (sized_same rv s) _ ?_
  have step := fifth rv s k
  rw [size, sext, source, show rv.plus 0 5 = 5 from rfl] at step
  exact step

/-- Read exactly the checked three, four or five bytes, with the input
record already advanced. The two shifts needed to split the word are
available in registers 6 and 7. -/
theorem drive_word {s : Registers} {m : RAM} {src left input format bytes : Nat} (k : Nat)
    (source : s 16 = src) (length : s 17 = left) (reader : s 11 = input)
    (fmt : s 8 = format) (limit : format < 4) (size : s 7 = bytes)
    (width : bytes = zstdLiteralProgram.compressedBytes format)
    (fits : bytes ≤ left) (room : input+16 ≤ 2^64) (endPtr : src+left < 2^64)
    (away : src+bytes ≤ input ∨ input+16 ≤ src) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+24) 43 s).drive m =
      (execute rv code j 67 t).drive (consume m input src left bytes) ∧
      t 5 = readLE m bytes src ∧ t 6 = 4*bytes ∧ t 7 = 4*bytes-2 ∧
      t 14 = src+bytes ∧ t 17 = left-bytes ∧
      ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 14 → i ≠ 16 → i ≠ 17 →
        i ≠ 28 → i ≠ 29 → t i = s i := by
  have bounds : 3 ≤ bytes ∧ bytes ≤ 5 := by
    change bytes = (if format < 2 then 3 else format+2) at width
    split at width <;> omega
  let after := consume m input src left bytes
  let b := fun i => readLE after 1 (src+i)
  let u := baseRegs rv s (src+bytes) (left-bytes) (b 0) (b 1) (b 2)
  have start : (execute rv code (k+24) 43 s).drive m =
      (execute rv code (k+11) 56 u).drive after := by
    rw [first_three rv s (k+11), source, length, reader, size,
      show rv.plus src bytes = src+bytes from Nat.mod_eq_of_lt (by omega),
      show rv.minus left bytes = left-bytes by change (left+2^64-bytes)%2^64 = _; omega,
      show rv.plus input 0 = input from Nat.mod_eq_of_lt (by omega),
      show rv.plus input 8 = input+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus src 1 = src+1 from Nat.mod_eq_of_lt (by omega),
      show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega),
      show rv.plus src 2 = src+2 from Nat.mod_eq_of_lt (by omega),
      Trace.drive, Trace.drive, Trace.drive, Trace.drive, Trace.drive]
    rfl
  have scale : u 6 = 4*bytes := by
    change rv.left (s 7) 2 = _
    rw [size]
    change (bytes <<< 2)%2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  obtain ⟨j, v, spare, more, partialWord, keep⟩ :=
    wide_word (s := u) (k+7) after source fmt rfl (low_word after src) limit width (by omega)
  obtain ⟨l, t, budget, finish, word, bits, same⟩ :=
    full_word (j-7) after ((keep 16 (by decide) (by decide)).trans source)
      ((keep 7 (by decide) (by decide)).trans size)
      ((keep 6 (by decide) (by decide)).trans scale) partialWord bounds (by omega)
  have stable (i : Nat) (a : i ≠ 5) (c : i ≠ 7) (d : i ≠ 16) (e : i ≠ 28) (g : i ≠ 29) :
      t i = u i := (same i a c d e g).trans (keep i a e)
  have read : readLE after bytes src = readLE m bytes src := by
    apply read_same
    intro p lo hi
    unfold after consume
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  rw [show j-7+7 = j by omega] at finish
  refine ⟨l, t, by omega, start.trans (more.trans finish), word.trans read,
    (stable 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans scale,
    bits, stable 14 (by decide) (by decide) (by decide) (by decide) (by decide),
    stable 17 (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro i a b' c d e g h q
  rw [stable i a c e h q]
  simp only [u, baseRegs, put, if_neg a, if_neg b', if_neg d, if_neg g, if_neg h, if_neg q]

end RegScript.RVReadLiterals
