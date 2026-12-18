import RegScript.ZstdEntropy
import RegScript.ZstdHeader
import RegScript.ZstdSource

/-! Correspondence for the FSE state and distribution loops of `z16.c`.
The array iteration follows the Clang declarations. The parser validates
skipped symbols one field at a time, retaining the partial input byte. -/

namespace RegScript.Zstd

private def build_fse_decl := r#"static void build_fse(Z16Entry *table, unsigned int log, const int16_t *freq, unsigned int count) {
    const unsigned int size = 1U << log;
    unsigned int high = size, pos = 0;
    uint16_t next[53];
    for (unsigned int s = 0; s < count; ++s) {
        if (freq[s] == -1)
            table[--high].symbol = (uint8_t)s;
        next[s] = freq[s] < 0 ? 1 : (uint16_t)freq[s];
    }
    const unsigned int step = (size >> 1) + (size >> 3) + 3;
    for (unsigned int s = 0; s < count; ++s) {
        for (int i = 0; i < freq[s]; ++i) {
            table[pos].symbol = (uint8_t)s;
            do {
                pos = (pos + step) & (size - 1);
            } while (pos >= high);
        }
    }
    for (unsigned int i = 0; i < size; ++i) {
        unsigned int state = next[table[i].symbol]++;
        unsigned int bits = log - floor_log2(state);
        table[i].bits = (uint8_t)bits;
        table[i].base = (uint16_t)((state << bits) - size);
    }
}"#

private def read_fse_decl := r#"static _Bool read_fse(Input *in, Z16Entry *table, unsigned int *log, unsigned int max_log, unsigned int alphabet) {
    Header h = {*in, 0, 0};
    unsigned int low;
    if (!read_field(&h, 4, &low) || low + 5 > max_log)
        return 0;
    *log = low + 5;
    unsigned int remaining = 1U << *log;
    int16_t freq[53] = {0};
    unsigned int count = 0, nonzero = 0;
    while (remaining)
        {
            if (count >= alphabet)
                return 0;
            unsigned int width = floor_log2(remaining + 1);
            unsigned int threshold = (2U << width) - remaining - 2;
            unsigned int value;
            if (!read_field(&h, width, &value))
                return 0;
            if (value >= threshold) {
                unsigned int extra;
                if (!read_field(&h, 1, &extra))
                    return 0;
                if (extra)
                    value += (1U << width) - threshold;
            }
            freq[count++] = (int16_t)((int)value - 1);
            if (value != 1) {
                remaining -= value ? value - 1 : 1;
                ++nonzero;
            } else {
                unsigned int skip;
                do {
                    if (!read_field(&h, 2, &skip))
                        return 0;
                    count += skip;
                    if (count >= alphabet)
                        return 0;
                } while (skip == 3);
            }
        }
    if (nonzero < 2)
        return 0;
    *in = h.in;
    build_fse(table, *log, freq, count);
    return 1;
}"#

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
    (p ++ List.replicate f.toNat s, if f = -1 then s :: r else r)) (pos, rare)

private theorem writes_eq (xs : List (Int × Nat)) (pos rare : List Nat) :
    symbolWrites xs pos rare =
      (pos ++ xs.flatMap fun (f, s) => List.replicate f.toNat s,
      (xs.filterMap fun (f, s) => if f = -1 then some s else none).reverse ++ rare) := by
  induction xs generalizing pos rare with
  | nil => simp [symbolWrites]
  | cons hd tl ih =>
    obtain ⟨f,s⟩ := hd
    simp only [symbolWrites, List.foldl_cons] at ih ⊢
    by_cases small : f = -1 <;> simp [small, ih]

/-- The C counter increment and shift. For valid frequencies, the initial
counter is their magnitude, including the -1 sentinel. -/
private def nativeAssemble (log : Nat) (freq : List Int) (positive rare slots : List Nat) :
    Option Table := do
  let mut symbols := Array.replicate positive.length 0
  for (pos, s) in slots.zip positive do
    symbols := symbols.setIfInBounds pos s
  let mut next := (freq.map (fun f => if f < 0 then 1 else f.toNat)).toArray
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
  have eq : freq.map (fun f => if f < 0 then 1 else f.toNat) = freq.map Int.natAbs := by
    apply List.map_congr_left
    intro f h
    have bound := List.all_eq_true.mp ok f h
    simp at bound
    split <;> omega
  funext positive rare slots
  simp only [nativeAssemble, assemble, eq, Nat.shiftLeft_eq, Nat.one_mul, ZstdFse.size]

def nativeBuildFse (log : Nat) (freq : List Int) : Option Table := do
  guard (5 ≤ log ∧ log ≤ 9)
  guard (freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log))
  guard (2 ≤ (freq.filter (· != 0)).length)
  let (positive, rare) := symbolWrites freq.zipIdx [] []
  guard (positive.length + rare.length = ZstdFse.size log)
  let slots ← ZstdFse.fill log positive.length rare.length
  nativeAssemble log freq positive rare slots

private theorem build_eq : nativeBuildFse = buildFse := by
  funext log freq
  by_cases ok : freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log)
  · simp only [nativeBuildFse, buildFse, buildWith, writes_eq, List.nil_append, List.append_nil,
      nativeAssemble_eq log freq ok]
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

private def skipFields (input : ByteArray) (pos count alphabet : Nat) :
    Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 => do
    let (skip, next) ← getField input pos 2
    guard (count + skip < alphabet)
    if skip = 3 then
      let (n, stop) ← skipFields input next (count + skip) alphabet fuel
      return (skip + n, stop)
    return (skip, next)

private theorem skipFields_eq (input : ByteArray) (pos count alphabet fuel : Nat) :
    skipFields input pos count alphabet fuel = (do
      let (n, stop) ← zeroRun bitRead input pos fuel
      guard (count + n < alphabet)
      return (n, stop)) := by
  induction fuel generalizing pos count with
  | zero => rfl
  | succ fuel ih =>
    simp only [skipFields, zeroRun, getField_eq, bind, pure, Option.bind_assoc]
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

private def nextCount (input : ByteArray) (pos remaining : Nat) : Option (Nat × Nat) := do
  let width := (remaining + 1).log2
  let thresh := (2 <<< width) - remaining - 2
  let (value, next) ← getField input pos width
  if thresh ≤ value then
    let (extra, stop) ← getField input next 1
    let value := if extra ≠ 0 then value + ((1 <<< width) - thresh) else value
    return (value, stop)
  return (value, next)

private theorem nextCount_eq (input : ByteArray) (pos remaining : Nat) :
    nextCount input pos remaining = (do
      let width := (remaining + 1).log2
      let low ← forward bitRead input pos width
      let more := decide (ZstdFse.threshold remaining ≤ low)
      let extra ← if more then forward bitRead input (pos + width) 1 else some 0
      let stop := pos + width + more.toNat
      return (ZstdFse.readCount remaining low (extra != 0), stop)) := by
  simp only [nextCount, Nat.shiftLeft_eq, getField_eq, Nat.one_mul, bind, pure,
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
    let (value, next) ← nextCount input pos remaining
    let counts := counts.push (Int.ofNat value - 1)
    if value ≠ 1 then
      let debit := if value = 0 then 1 else value - 1
      getCounts input alphabet next (remaining - debit) counts fuel
    else
      let (skip, stop) ← skipFields input next counts.size alphabet alphabet
      getCounts input alphabet stop remaining (counts ++ Array.replicate skip 0) fuel

private theorem getCounts_eq : getCounts = distribution bitRead := by
  funext input alphabet pos remaining counts fuel
  induction fuel generalizing pos remaining counts with
  | zero => rfl
  | succ fuel ih =>
    have same (v : Nat) :
        (if v = 0 then 1 else v - 1) = v - 1 + ZstdFse.tailSlot v := by
      unfold ZstdFse.tailSlot
      split <;> omega
    simp only [getCounts, distribution, nextCount_eq, skipFields_eq, ih, bind, pure,
      Option.bind_assoc, Option.bind_some, ne_eq, ite_not, same]
    split
    · rfl
    congr 1
    funext _
    congr 1
    funext y
    split <;> simp only [Option.bind_assoc, Option.bind_some]

def nativeReadFse (input : ByteArray) (maxLog alphabet : Nat) : Option (Table × ByteArray) := do
  let (low, next) ← getField input 0 4
  let log := low + 5
  guard (log ≤ maxLog)
  let (counts, stop) ← getCounts input alphabet next (1 <<< log) #[] (alphabet + 1)
  return (← nativeBuildFse log counts, input.extract stop input.size)

private theorem read_eq : nativeReadFse = readFse wordRead := by
  funext input maxLog alphabet
  simp [nativeReadFse, readFse, readFseWith, getField_eq, getCounts_eq, build_eq,
    wordRead_eq, Nat.shiftLeft_eq, ZstdFse.size, Option.bind_assoc]

/-- Check complete declarations together with their all-input refinements.
The native form includes direct table updates, Header refills, threshold
branching and the rejection before each skipped run can overflow. -/
theorem nativeFse_source :
    z16Function! "build_fse" = build_fse_decl ∧
    z16Function! "read_fse" = read_fse_decl ∧
    nativeBuildFse = buildFse ∧ nativeReadFse = readFse wordRead :=
  ⟨rfl, rfl, build_eq, read_eq⟩

theorem nativeBuildFse_eq : nativeBuildFse = buildFse := nativeFse_source.2.2.1

theorem nativeReadFse_eq : nativeReadFse = readFse wordRead := nativeFse_source.2.2.2

end RegScript.Zstd
