import RegScript.ZstdEntropy
import RegScript.ZstdHeader
import RegScript.FseTrees

/-! Correspondence for the FSE state and distribution loops of `z16.c`.
The array iteration follows the Clang declarations. The parser validates
skipped symbols one field at a time, retaining the partial input byte. -/

namespace RegScript.Zstd

open RestrictedC

set_option maxRecDepth 4096 in
theorem build_fse_source :
    cTree! "../p2mr-program-compression/z16.c" "build_fse" ["-D_FORTIFY_SOURCE=0"] =
      buildProgram.tree := rfl

set_option maxRecDepth 4096 in
theorem read_fse_source :
    cTree! "../p2mr-program-compression/z16.c" "read_fse" ["-D_FORTIFY_SOURCE=0"] =
      readProgram.tree buildProgram.capacity := rfl

/-- The same local capacity backs the count array and the next-state
counters. A count read on the live path fits the signed declaration. -/
theorem freq_bounds {alphabet count remaining low : Nat}
    (cap : alphabet ≤ 53) (valid : count < alphabet)
    (live : 0 < remaining) (room : remaining ≤ 512)
    (fits : low < ZstdFse.radix remaining) (extra : Bool) :
    let n := (ZstdFse.readCount remaining low extra : Int) - (readProgram.countBias : Int)
    count < buildProgram.capacity ∧ -1 ≤ n ∧ n ≤ 512 := by
  have bound := ZstdFse.readCount_bound live fits extra
  dsimp only [readProgram, buildProgram] at bound ⊢
  omega

private theorem walk_eq (log high pos left fuel : Nat) :
    buildProgram.walk (2^log) high pos left fuel = ZstdFse.walk log high pos left fuel := by
  induction fuel generalizing pos left with
  | zero => rfl
  | succ n ih =>
    rw [FseBuilder.walk, ZstdFse.walk,
      show buildProgram.advance (2^log) pos = ZstdFse.advance log pos by rfl]
    by_cases h : pos < high
    · simp [h, show ¬ pos ≥ high by omega, ih]
    · simp [h, show pos ≥ high by omega, ih]

private theorem fill_eq : buildProgram.fill = ZstdFse.fill := by
  funext log positive rare
  unfold FseBuilder.fill ZstdFse.fill
  dsimp only
  rw [Nat.shiftLeft_eq, Nat.one_mul, walk_eq]
  rfl

private def buildEntry (log s : Nat) (acc : Array Nat × Array Entry) :
    Option (ForInStep (Array Nat × Array Entry)) := do
  let state ← acc.1[s]?
  let bits := log - state.log2
  let e : Entry := ⟨state * 2 ^ bits - ZstdFse.size log, s, bits⟩
  return .yield (acc.1.setIfInBounds s (state + 1), acc.2.push e)

private theorem entries_bound {log : Nat} {symbols : List Nat}
    {acc final : Array Nat × Array Entry}
    (initial : ∀ e ∈ acc.2, e.bits ≤ log)
    (ok : forIn symbols acc (buildEntry log) = some final) :
    ∀ e ∈ final.2, e.bits ≤ log := by
  induction symbols generalizing acc with
  | nil =>
    simp at ok
    exact ok ▸ initial
  | cons s rest ih =>
    rw [List.forIn_cons] at ok
    cases h : acc.1[s]? with
    | none => simp [buildEntry, h] at ok
    | some val =>
      simp only [buildEntry, bind, pure, h, Option.bind_some] at ok
      apply ih _ ok
      intro e he
      rcases Array.mem_push.mp he with old | rfl
      · exact initial e old
      · exact Nat.sub_le ..

theorem buildFse_bound {log freq table} (ok : buildFse log freq = some table) :
    table.log = log ∧ log ≤ 9 ∧ ∀ e ∈ table.entries, e.bits ≤ log := by
  simp only [buildFse, buildWith, assemble, bind, pure, Option.some.injEq, Option.bind_eq_some_iff] at ok
  obtain ⟨_, logOk, _, _, _, _, _, _, _, _, _, _, group, read, rfl⟩ := ok
  refine ⟨rfl, ?_, ?_⟩
  · simp [guard] at logOk
    exact logOk.2
  · rw [← Array.forIn_toList] at read
    exact entries_bound (by simp) read

theorem readFse_bound {read input maxLog alphabet table tail}
    (ok : readFse read input maxLog alphabet = some (table, tail)) :
    table.log ≤ 9 ∧ ∀ e ∈ table.entries, e.bits ≤ 9 := by
  simp [readFse, readFseWith, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, t, build, rfl, _⟩ := ok
  obtain ⟨eq, bounded, entries⟩ := buildFse_bound build
  exact ⟨eq ▸ bounded, fun e h => Nat.le_trans (entries e h) bounded⟩

/-- Accumulate the positive symbol writes in input order. Each rare
symbol is placed below all earlier rare symbols by `table[--high]`. -/
private def symbolWrites (xs : List (Int × Nat)) (pos rare : List Nat) : List Nat × List Nat :=
  xs.foldl (fun (p, r) (f, s) =>
    (p ++ List.replicate f.toNat s, if f = -(buildProgram.rare : Int) then s :: r else r)) (pos, rare)

private theorem writes_eq (xs : List (Int × Nat)) (pos rare : List Nat) :
    symbolWrites xs pos rare =
      (pos ++ xs.flatMap fun (f, s) => List.replicate f.toNat s,
      (xs.filterMap fun (f, s) => if f = -1 then some s else none).reverse ++ rare) := by
  induction xs generalizing pos rare with
  | nil => simp [symbolWrites]
  | cons hd tl ih =>
    obtain ⟨f,s⟩ := hd
    simp only [symbolWrites, buildProgram, Int.ofNat_one, List.foldl_cons] at ih ⊢
    by_cases small : f = -1 <;> simp [small, ih]

/-- The C counter increment and shift. For valid frequencies, the initial
counter is their magnitude, including the -1 sentinel. -/
private def nativeAssemble (log : Nat) (freq : List Int) (positive rare slots : List Nat) :
    Option Table := do
  let mut symbols := Array.replicate positive.length 0
  for (pos, s) in slots.zip positive do
    symbols := symbols.setIfInBounds pos s
  let mut next := (freq.map buildProgram.counter).toArray
  let mut entries := #[]
  for s in symbols ++ rare.toArray do
    let state ← next[s]?
    next := next.setIfInBounds s (state + 1)
    let bits := log - state.log2
    entries := entries.push (Entry.mk ((state <<< bits) - (1 <<< log)) s bits)
  return ⟨log, entries⟩

private theorem nativeAssemble_eq (log : Nat) (freq : List Int)
    (ok : freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log)) :
    nativeAssemble log freq = assemble log freq := by
  have eq : freq.map buildProgram.counter = freq.map Int.natAbs := by
    apply List.map_congr_left
    intro f h
    have bound := List.all_eq_true.mp ok f h
    simp at bound
    simp only [FseBuilder.counter, buildProgram]
    split <;> omega
  funext positive rare slots
  simp only [nativeAssemble, assemble, eq, Nat.shiftLeft_eq, Nat.one_mul, ZstdFse.size]

def nativeBuildFse (log : Nat) (freq : List Int) : Option Table := do
  guard (5 ≤ log ∧ log ≤ 9)
  guard (freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log))
  guard (readProgram.minLive ≤ (freq.filter (· != 0)).length)
  let (positive, rare) := symbolWrites freq.zipIdx [] []
  guard (positive.length + rare.length = ZstdFse.size log)
  let slots ← buildProgram.fill log positive.length rare.length
  nativeAssemble log freq positive rare slots

theorem nativeBuildFse_eq : nativeBuildFse = buildFse := by
  funext log freq
  by_cases ok : freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log)
  · simp only [nativeBuildFse, fill_eq, readProgram, buildFse, buildWith, writes_eq, List.nil_append, List.append_nil,
      nativeAssemble_eq log freq ok]
    rfl
  · simp [nativeBuildFse, buildFse, buildWith, guard, ok]
    rfl

/-- Header cursor projection. A successful read leaves exactly
`headerAt input (pos + width)`, so no unread high bit is discarded
between count fields. -/
private def getField (input : ByteArray) (pos width : Nat) : Option (Nat × Nat) := do
  guard (pos ≤ input.size * 8)
  let (v, h) ← takeField input width (headerAt input pos) ((width + 7)/8 + 1)
  return (v, 8 * h.next - h.available)

private theorem getField_eq (input : ByteArray) (pos width : Nat) :
    getField input pos width = do
      let v ← forward bitRead input pos width
      return (v, pos + width) := by
  unfold getField forward
  by_cases ok : pos ≤ input.size * 8
  · have step := takeField_eq input pos ((pos + 7) / 8) width ((width+7)/8+1)
      (by omega) (by omega) (by omega) (by omega)
    unfold headerAt
    rw [step]
    by_cases enough : pos + width ≤ input.size * 8
    · simp [guard, ok, enough, headerAt, buffered]
      omega
    · simp [guard, ok, enough]
      rfl
  · have bad : ¬ pos + width ≤ input.size * 8 := by omega
    simp [guard, ok, bad]
    rfl

private theorem skipFields_eq (input : ByteArray) (pos count alphabet fuel : Nat) :
    readProgram.skip (getField input) pos count alphabet fuel = (do
      let (n, stop) ← zeroRun bitRead input pos fuel
      guard (count + n < alphabet)
      return (n, stop)) := by
  induction fuel generalizing pos count with
  | zero => rfl
  | succ fuel ih =>
    rw [FseReader.skip]
    simp only [zeroRun, getField_eq, bind, pure, Option.bind_assoc,
      show readProgram.skipBits = 2 by rfl, show readProgram.more = 3 by rfl]
    cases read : forward bitRead input pos 2 with
    | none => rfl
    | some skip =>
      have bound : skip < 4 := by
        simp [forward, guard, Option.bind_eq_some_iff] at read
        rw [← read.2]
        exact bitRead_bound input pos 2
      by_cases three : skip = 3
      · simp [three, ih, guard]
        cases zeroRun bitRead input (pos + 2) fuel with
        | none => split <;> rfl
        | some pair =>
          obtain ⟨n, stop⟩ := pair
          simp only [Option.bind_some]
          rw [Nat.add_assoc]
          split <;> split <;> first | rfl | omega
      · have small : skip < 3 := by omega
        simp [three, small]

private theorem nextCount_eq (input : ByteArray) (pos remaining : Nat) :
    readProgram.count (getField input) pos remaining = (do
      let width := (remaining + 1).log2
      let low ← forward bitRead input pos width
      let more := decide (ZstdFse.threshold remaining ≤ low)
      let extra ← if more then forward bitRead input (pos + width) 1 else some 0
      let stop := pos + width + more.toNat
      return (ZstdFse.readCount remaining low (extra != 0), stop)) := by
  simp only [FseReader.count, FseReader.width, FseReader.threshold, readProgram, Nat.shiftLeft_eq, getField_eq, Nat.one_mul, bind, pure,
    Option.bind_assoc, ZstdFse.readCount, ZstdFse.threshold, ZstdFse.radix]
  cases forward bitRead input pos (remaining + 1).log2 with
  | none => rfl
  | some v =>
    by_cases more : 2 * 2 ^ (remaining + 1).log2 ≤ v + 2 + remaining
    · simp [more, bne_iff_ne]
    · simp [more]

private def getCounts (input : ByteArray) (alphabet pos remaining : Nat)
    (counts : Array Int) : Nat → Option (List Int × Nat)
  | 0 => none
  | fuel + 1 => do
    if remaining = 0 then return (counts.toList, (pos + 7)/8)
    guard (counts.size < alphabet)
    let (value, next) ← readProgram.count (getField input) pos remaining
    let counts := counts.push (Int.ofNat value - (readProgram.countBias : Int))
    if value ≠ readProgram.countBias then
      let debit := readProgram.debit value
      getCounts input alphabet next (remaining - debit) counts fuel
    else
      let (skip, stop) ← readProgram.skip (getField input) next counts.size alphabet alphabet
      getCounts input alphabet stop remaining (counts ++ Array.replicate skip 0) fuel

private theorem getCounts_eq : getCounts = distribution bitRead := by
  funext input alphabet pos remaining counts fuel
  induction fuel generalizing pos remaining counts with
  | zero => rfl
  | succ fuel ih =>
    have same (v : Nat) :
        readProgram.debit v = v - 1 + ZstdFse.tailSlot v := by
      simp only [FseReader.debit, readProgram, ZstdFse.tailSlot]
      split <;> omega
    simp only [getCounts, distribution, nextCount_eq, skipFields_eq, ih, bind, pure,
      Option.bind_assoc, Option.bind_some, ne_eq, ite_not, same,
      show readProgram.countBias = 1 by rfl, Int.ofNat_one]
    split
    · rfl
    congr 1
    funext _
    congr 1
    funext y
    split <;> simp only [Option.bind_assoc, Option.bind_some]

def nativeReadFse (input : ByteArray) (maxLog alphabet : Nat) : Option (Table × ByteArray) := do
  let (low, next) ← getField input 0 readProgram.logBits
  let log := low + readProgram.logBias
  guard (log ≤ maxLog)
  let (counts, stop) ← getCounts input alphabet next (1 <<< log) #[] (alphabet + 1)
  return (← nativeBuildFse log counts, input.extract stop input.size)

theorem nativeReadFse_eq : nativeReadFse = readFse wordRead := by
  funext input maxLog alphabet
  simp [nativeReadFse, readFse, readFseWith, getField_eq, getCounts_eq, nativeBuildFse_eq,
    readProgram, wordRead_eq, Nat.shiftLeft_eq, ZstdFse.size, Option.bind_assoc]
  rfl

end RegScript.Zstd
