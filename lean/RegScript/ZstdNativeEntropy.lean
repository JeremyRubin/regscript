import RegScript.ZstdNativeFse

/-! C weight decoding and construction of the compact Huffman table.
The C symbol pass writes in input order. Each cursor initially points
to its rank's first cell. Every subsequent write increases only that
cursor. `rank_write` accounts for the resulting absolute addresses. -/
namespace RegScript.Zstd

private def read_weights_decl := r#"static _Bool read_weights(Input in, uint8_t weights[256], unsigned int *count) {
    Z16Entry table[64];
    unsigned int log;
    Bits b;
    if (!read_fse(&in, table, &log, 6, 12) || !start_bits(&b, in) || b.left < 2 * log)
        return 0;
    uint64_t word = look(&b);
    unsigned int first = field(&word, log);
    unsigned int second = field(&word, log);
    b.left -= 2 * log;
    for (unsigned int i = 0; i < 254; ++i) {
        Z16Entry entry = table[first];
        weights[i] = entry.symbol;
        if (entry.bits > b.left) {
            weights[i + 1] = table[second].symbol;
            *count = i + 2;
            return 1;
        }
        first = second;
        word = look(&b);
        second = entry.base + field(&word, entry.bits);
        b.left -= entry.bits;
    }
    return 0;
}"#

private def read_huffman_decl := r#"static _Bool read_huffman(Input *in, uint16_t *table, unsigned int *log) {
    const uint8_t *header = take(in, 1);
    if (!header)
        return 0;
    unsigned int count;
    uint8_t weights[256];
    if (*header >= 128) {
        count = *header - 127;
        const uint8_t *p = take(in, (count + 1) / 2);
        if (!p)
            return 0;
        for (unsigned int i = 0; i < count; ++i)
            weights[i] = i & 1 ? p[i / 2] & 15 : p[i / 2] >> 4;
    } else {
        Input encoded = {take(in, *header), *header};
        if (!encoded.p || !read_weights(encoded, weights, &count))
            return 0;
    }
    unsigned int total = 0, ranks[12] = {0};
    for (unsigned int i = 0; i < count; ++i) {
        unsigned int w = weights[i];
        if (w > 11)
            return 0;
        if (w)
            total += 1U << (w - 1);
        ++ranks[w];
    }
    if (!total || total >= 2048)
        return 0;
    *log = floor_log2(total) + 1;
    unsigned int rest = (1U << *log) - total;
    if (rest & (rest - 1))
        return 0;
    unsigned int last = floor_log2(rest) + 1;
    weights[count++] = (uint8_t)last;
    ++ranks[last];
    if (ranks[1] < 2 || (ranks[1] & 1))
        return 0;
    unsigned int pos = 0;
    for (unsigned int w = 1; w <= *log; ++w) {
        unsigned int n = ranks[w] << (w - 1);
        ranks[w] = pos;
        pos += n;
    }
    for (unsigned int i = 0; i < count; ++i) {
        unsigned int w = weights[i];
        if (!w)
            continue;
        uint16_t entry = (uint16_t)((i << 8) | (*log + 1 - w));
        for (unsigned int n = 1U << (w - 1); n; --n)
            table[ranks[w]++] = entry;
    }
    return 1;
}"#

private def emitWeights (input : ByteArray) (table : Table)
    (left first second : Nat) (out : Array Nat) : Nat → Option (List Nat)
  | 0 => none
  | fuel + 1 => do
    let entry ← table.entries[first]?
    let out := out.push entry.symbol
    if entry.bits > left then return (out.push (← table.entries[second]?).symbol).toList
    let word := look input left
    let next := entry.base + lookField word 0 entry.bits
    emitWeights input table (left - entry.bits) second next out fuel

private theorem emitWeights_eq (input : ByteArray) (table : Table)
    (bounded : ∀ e ∈ table.entries, e.bits ≤ 9)
    (left first second : Nat) (out : Array Nat) (fuel : Nat) :
    emitWeights input table left first second out fuel =
      (weightsLoop bitRead input table left first second fuel).map (out.toList ++ ·) := by
  induction fuel generalizing left first second out with
  | zero => rfl
  | succ n ih =>
    rw [emitWeights, weightsLoop]
    cases get : table.entries[first]? with
    | none => rfl
    | some entry =>
      have small := bounded entry (Array.mem_of_getElem? get)
      by_cases done : left < entry.bits
      · simp [done, Option.map_bind]
        cases table.entries[second]? <;> simp
      · simp [done, field, guard, Nat.le_of_not_lt done, ih,
          lookField_eq input left 0 entry.bits (by omega) (by omega)]
        cases weightsLoop bitRead input table (left - entry.bits) second
            (entry.base + bitRead input (left - entry.bits) entry.bits) n <;> simp

private def nativeReadWeights (input : ByteArray) : Option (List Nat) := do
  let (table, stream) ← nativeReadFse input 6 12
  let left ← startBits stream
  guard (2 * table.log ≤ left)
  let word := look stream left
  let first := lookField word 0 table.log
  let second := lookField word table.log table.log
  emitWeights stream table (left - 2 * table.log) first second #[] 254

private theorem nativeReadWeights_eq : nativeReadWeights = readWeights buildFse wordRead := by
  funext input
  rw [nativeReadWeights, nativeReadFse_eq, readWeights, wordRead_eq]
  unfold readFse
  cases tab : readFseWith buildFse bitRead input 6 12 with
  | none => rfl
  | some pair =>
    obtain ⟨table, stream⟩ := pair
    obtain ⟨logSize, bound⟩ := readFse_bound tab
    cases h : startBits stream with
    | none => simp [h]
    | some left =>
      by_cases room : 2 * table.log ≤ left
      · simp [h, guard, room, field, emitWeights_eq _ _ bound,
          show table.log ≤ left by omega, show table.log ≤ left - table.log by omega,
          lookField_eq stream left 0 table.log (by omega) (by omega),
          lookField_eq stream left table.log table.log (by omega) (by omega),
          show left - 2 * table.log = left - table.log - table.log by omega]
      · by_cases one : table.log ≤ left
        · simp [h, guard, room, field, one, show ¬ table.log ≤ left - table.log by omega]
          rfl
        · simp [h, guard, room, field, one]
          rfl

private abbrev Run := Nat × Code
private abbrev Ranks := Nat → Array Run

private def runFor (log w s : Nat) : Run :=
  (1 <<< (w - 1), ⟨s.toUInt8, (log + 1 - w).toUInt8⟩)

/-- Split the flat table into one slice per rank. A write advances exactly
one rank cursor, even when symbols of other weights intervene. -/
private def writeRanks (log : Nat) (entries : List (Nat × Nat)) (initial : Ranks) : Ranks :=
  entries.foldl (fun ranks (w, s) =>
    if w = 0 then ranks else
      fun k => if w = k then (ranks k).push (runFor log w s) else ranks k) initial

private def rankRuns (log : Nat) (weights : List Nat) (w : Nat) : List Run :=
  (writeRanks log weights.zipIdx (fun _ => #[]) w).toList

private def nativeRuns (log : Nat) (weights : List Nat) :=
  (List.range' 1 log).flatMap (rankRuns log weights)

private def selected (log w : Nat) (entries : List (Nat × Nat)) :=
  entries.filterMap fun (v, s) => if v = w then some (runFor log w s) else none

private theorem writeRanks_eq (log : Nat) (entries : List (Nat × Nat)) (initial : Ranks)
    {w : Nat} (used : 0 < w) :
    (writeRanks log entries initial w).toList = (initial w).toList ++ selected log w entries := by
  induction entries generalizing initial with
  | nil => simp [writeRanks, selected]
  | cons hd tail ih =>
    obtain ⟨v, s⟩ := hd
    simp only [writeRanks, selected, List.foldl_cons, List.filterMap_cons] at ih ⊢
    by_cases empty : v = 0
    · simp [empty, Nat.ne_of_lt used, ih]
    · by_cases same : v = w <;> simp [empty, same, ih, Nat.ne_of_gt used]

private theorem nativeRuns_eq (log : Nat) (weights : List Nat) :
    nativeRuns log weights = (List.range' 1 log).flatMap fun w =>
      weights.zipIdx.filterMap fun (v, s) =>
        if v = w then some (weightSize w, Code.mk s.toUInt8 (log + 1 - w).toUInt8) else none := by
  rw [nativeRuns, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro w hw
  have positive : 0 < w := by
    simp [List.mem_range'] at hw
    omega
  simp [rankRuns, writeRanks_eq _ _ _ positive, selected, runFor, weightSize,
    Nat.ne_of_gt positive, Nat.shiftLeft_eq]

private def expand (runs : List Run) :=
  runs.flatMap fun (n, code) => List.replicate n code

private theorem rankLength (log w : Nat) (weights : List Nat) (start : Nat) :
    (expand (selected log w (weights.zipIdx start))).length = weights.count w <<< (w-1) := by
  induction weights generalizing start with
  | nil => simp [expand, selected]
  | cons v vs ih =>
    simp only [expand, selected] at ih ⊢
    by_cases eq : v = w
    · subst v
      simp only [List.zipIdx_cons, List.filterMap_cons, if_true, List.flatMap_cons,
        List.length_append, List.length_replicate, List.count_cons_self, ih]
      simp [runFor, Nat.shiftLeft_eq, Nat.add_mul, Nat.add_comm]
    · simp [eq, ih]

/-- Initial rank address as computed by the C prefix sum loop. -/
def rankStart (weights : List Nat) (w : Nat) :=
  ((List.range' 1 (w-1)).map fun v => weights.count v <<< (v-1)).sum

private theorem beforeLength (log : Nat) (weights : List Nat) (w : Nat) :
    (expand ((List.range' 1 (w-1)).flatMap (rankRuns log weights))).length = rankStart weights w := by
  unfold rankStart expand
  rw [List.flatMap_assoc, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro v hv
  have positive : 0 < v := by
    simp [List.mem_range'] at hv
    omega
  simp only [rankRuns, writeRanks_eq _ _ _ positive, List.nil_append]
  exact rankLength ..

/-- For every write in the symbol-major C loop, the absolute index
`ranks[w]++` is the next cell of this very symbol in the final table.
The offset counts earlier writes to this rank only. -/
theorem rank_write (log : Nat) (before after : List Nat) (w j : Nat)
    (used : 0 < w) (small : w ≤ log) (cell : j < 1 <<< (w - 1)) :
    let weights := before ++ w :: after
    let start := rankStart weights w
    let earlier := before.count w <<< (w-1)
    (expand (nativeRuns log weights))[start + earlier + j]? =
      some ⟨before.length.toUInt8, (log + 1 - w).toUInt8⟩ := by
  have ranks : List.range' 1 log =
      List.range' 1 (w - 1) ++ w :: List.range' (w + 1) (log - w) := by
    have h := List.range'_append (s := 1) (step := 1) (m := w-1) (n := log-w+1)
    rw [show 1 + 1 * (w - 1) = w by omega, show w-1 + (log-w+1) = log by omega,
      List.range'_succ] at h
    exact h.symm
  have ex (xs ys : List Run) : expand (xs ++ ys) = expand xs ++ expand ys := by
    simp [expand]
  dsimp only
  unfold nativeRuns
  rw [ranks, List.flatMap_append, List.flatMap_cons, ex,
    List.getElem?_append_right (by rw [beforeLength, Nat.add_assoc]; exact Nat.le_add_right ..), beforeLength,
    Nat.add_assoc, Nat.add_sub_cancel_left, ex]
  have seg : rankRuns log (before ++ w :: after) w =
      selected log w before.zipIdx ++ runFor log w before.length ::
        selected log w (after.zipIdx (before.length + 1)) := by
    simp [rankRuns, writeRanks_eq _ _ _ used, selected, List.zipIdx_append]
  rw [seg, ex, List.append_assoc, List.getElem?_append_right (by rw [rankLength]; omega),
    rankLength, Nat.add_sub_cancel_left]
  simp only [expand, List.flatMap_cons, List.append_assoc]
  rw [List.getElem?_append_left (by rw [List.length_replicate]; exact cell),
    List.getElem?_replicate]
  exact if_pos cell

private def tally (total : Nat) (ranks : Nat → Nat) :
    List Nat → Option (Nat × (Nat → Nat))
  | [] => some (total, ranks)
  | w :: ws => do
    guard (w ≤ 11)
    let total := if w = 0 then total else total + (1 <<< (w-1))
    tally total (fun v => ranks v + if w = v then 1 else 0) ws

private theorem tally_eq (total : Nat) (ranks : Nat → Nat) (ws : List Nat) :
    tally total ranks ws = (do
      guard (ws.all (· ≤ 11))
      return (total + (ws.map weightSize).sum, fun v => ranks v + ws.count v)) := by
  induction ws generalizing total ranks with
  | nil => simp [tally, guard]
  | cons w ws ih =>
    by_cases fit : w ≤ 11
    · by_cases all : ws.all (· ≤ 11)
      · simp [tally, ih, guard, fit, all, weightSize, Nat.shiftLeft_eq, List.count_cons]
        constructor
        · split <;> omega
        · funext v
          omega
      · simp [tally, ih, fit, guard, all]
        rfl
    · simp [tally, fit, guard]
      rfl

private theorem mask_power (n : Nat) (pos : n ≠ 0) :
    n &&& (n - 1) = 0 ↔ n = 2 ^ n.log2 := by
  rw [Nat.and_sub_one_eq_zero_iff_isPowerOfTwo pos]
  constructor
  · rintro ⟨k, rfl⟩
    rw [Nat.log2_two_pow]
  · intro h
    exact ⟨_, h⟩

private def tableFromWeights (weights : List Nat) : Option Huffman := do
  let (total, ranks) ← tally 0 (fun _ => 0) weights
  guard (0 < total ∧ total < 2048)
  let log := total.log2 + 1
  let rest := (1 <<< log) - total
  guard (rest &&& (rest - 1) = 0)
  let last := rest.log2 + 1
  let rank1 := ranks 1 + (if last = 1 then 1 else 0)
  guard (2 ≤ rank1 ∧ rank1 &&& 1 = 0)
  return ⟨log, nativeRuns log (weights ++ [last])⟩

private theorem tableFromWeights_eq (weights : List Nat) :
    tableFromWeights weights = (do
      guard (weights.all (· ≤ 11))
      let total := (weights.map weightSize).sum
      guard (0 < total ∧ total < 2048)
      let log := total.log2 + 1
      let rest := 2 ^ log - total
      guard (rest = 2 ^ rest.log2)
      let weights := weights ++ [rest.log2 + 1]
      let rank1 := weights.count 1
      guard (2 ≤ rank1 ∧ rank1 % 2 = 0)
      let runs := (List.range' 1 log).flatMap fun w => weights.zipIdx.filterMap fun (v, s) =>
        if v = w then some (weightSize w, Code.mk s.toUInt8 (log + 1 - w).toUInt8) else none
      return ⟨log, runs⟩) := by
  have valid (n : Nat) : 2^(n.log2 + 1) - n ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt Nat.lt_log2_self)
  have parity (n : Nat) : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
  simp [tableFromWeights, tally_eq, Nat.shiftLeft_eq, mask_power _ (valid _), nativeRuns_eq,
    parity, List.count_cons, Option.bind_assoc]

def nativeReadHuffman (input : ByteArray) : Option (Huffman × ByteArray) := do
  let header ← le input 0 1
  let (weights, size) ← if 128 ≤ header then do
      let count := header - 127
      let size := (count + 1) / 2
      let p ← slice input 1 size
      let weights := (List.range count).map fun i =>
        let b := byteAt p (i/2)
        if i &&& 1 = 0 then b >>> 4 else b &&& 15
      pure (weights, size)
    else do
      let encoded ← slice input 1 header
      pure (← nativeReadWeights encoded, header)
  return (← tableFromWeights weights, input.extract (size + 1) input.size)

private theorem huffman_eq : nativeReadHuffman = readHuffman buildFse wordRead := by
  funext input
  have parity (n : Nat) : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
  have nibble (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
  unfold nativeReadHuffman readHuffman
  cases h : le input 0 1 with
  | none => rfl
  | some header =>
    by_cases high : 128 ≤ header
    · simp only [pure, bind, if_pos high, if_neg (Nat.not_lt.mpr high), Option.bind_assoc,
        Option.bind_some, tableFromWeights_eq, parity, nibble, Nat.shiftRight_eq_div_pow]
    · simp only [pure, bind, if_neg high, if_pos (Nat.lt_of_not_ge high), Option.bind_assoc,
        Option.bind_some, tableFromWeights_eq, nativeReadWeights_eq]

/-- Paired declaration and parser correspondence, including compressed
weights, the omitted last weight, and exact placement of every rank. -/
theorem nativeHuffman_source :
    z16Function! "read_weights" = read_weights_decl ∧
    z16Function! "read_huffman" = read_huffman_decl ∧
    nativeReadWeights = readWeights buildFse wordRead ∧
    nativeReadHuffman = readHuffman buildFse wordRead :=
  ⟨rfl, rfl, nativeReadWeights_eq, huffman_eq⟩

theorem nativeReadHuffman_eq : nativeReadHuffman = readHuffman buildFse wordRead :=
  nativeHuffman_source.2.2.2

end RegScript.Zstd
