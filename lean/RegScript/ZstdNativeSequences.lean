import RegScript.ZstdBlock
import RegScript.ZstdNativeFse
import RegScript.ZstdSource

/-! Fused sequence execution in the compact Zstd decoder. The sequence
list retained here is a ghost trace for accounting. No consumer of a
match waits for a later sequence, and no decoded match is read back
from the trace. A rejected block discards its partial output. -/
namespace RegScript.Zstd

open ZstdBounds (Sequence block sequences)

private def sequence_table_decl := r#"static _Bool sequence_table(Frame *f, Input *in, Z16Entry *table, unsigned int type, unsigned int mode) {
    static const unsigned int alphabet[] = {36, 32, 53};
    static const unsigned int max_log[] = {9, 8, 9};
    static const unsigned int default_log[] = {6, 5, 6};
    static const unsigned int sizes[] = {36, 29, 53};
    static const int16_t *const defaults[] = {LL_DEFAULT, OF_DEFAULT, ML_DEFAULT};
    unsigned int *log = &f->log[type];
    if (mode == 3)
        return f->have_sequences;
    if (mode == 2)
        return read_fse(in, table, log, max_log[type], alphabet[type]);
    if (mode == 1) {
        const uint8_t *symbol = take(in, 1);
        if (!symbol || *symbol >= alphabet[type])
            return 0;
        table[0] = (Z16Entry){0, *symbol, 0};
        *log = 0;
    } else {
        *log = default_log[type];
        build_fse(table, *log, defaults[type], sizes[type]);
    }
    return 1;
}"#

private def compressed_block_decl := r#"static _Bool compressed_block(Frame *f, Input in, Output *out, unsigned int limit) {
    Literals lit;
    if (!read_literals(f, &in, limit, &lit))
        return 0;
    const uint8_t *head = take(&in, 1);
    if (!head)
        return 0;
    if (!*head)
        return !in.n && lit.left && emit_literals(f, out, &lit, lit.left);
    unsigned int count = *head;
    if (count >= 128) {
        const uint8_t *next = take(&in, count == 255 ? 2 : 1);
        if (!next)
            return 0;
        count = count == 255 ? 32512U + le16(next) : ((count - 128) << 8) + *next;
    }
    unsigned int room = limit - lit.left;
    if (!count || count > room / 3)
        return 0;
    Z16Workspace *w = f->work;
    const uint8_t *modes = take(&in, 1);
    if (!modes || (*modes & 3) || !sequence_table(f, &in, w->lengths, LL, *modes >> 6) || !sequence_table(f, &in, w->offsets, OF, (*modes >> 4) & 3) || !sequence_table(f, &in, w->matches, ML, (*modes >> 2) & 3))
        return 0;
    f->have_sequences = 1;
    Bits b;
    unsigned int start = f->log[LL] + f->log[OF] + f->log[ML];
    if (!start_bits(&b, in) || start > b.left)
        return 0;
    uint64_t word = look(&b);
    unsigned int ll = field(&word, f->log[LL]);
    unsigned int of = field(&word, f->log[OF]);
    unsigned int ml = field(&word, f->log[ML]);
    b.left -= start;
    while (count--)
        {
            Z16Entry l = w->lengths[ll], o = w->offsets[of], m = w->matches[ml];
            if (o.symbol > 17)
                return 0;
            word = look(&b);
            unsigned int offset = (1U << o.symbol) + field(&word, o.symbol);
            unsigned int match = ML_BASE[m.symbol] + field(&word, ML_BITS[m.symbol]);
            unsigned int length = LL_BASE[l.symbol] + field(&word, LL_BITS[l.symbol]);
            unsigned int used = o.symbol + ML_BITS[m.symbol] + LL_BITS[l.symbol];
            if (used > b.left || length > lit.left || match > room)
                return 0;
            b.left -= used;
            room -= match;
            if (count) {
                unsigned int step = l.bits + m.bits + o.bits;
                if (step > b.left)
                    return 0;
                if (used + step > 57)
                    word = look(&b);
                ll = l.base + field(&word, l.bits);
                ml = m.base + field(&word, m.bits);
                of = o.base + field(&word, o.bits);
                b.left -= step;
            }
            unsigned int distance = resolve_offset(offset, !length, f->recent);
            unsigned int here = out->tape ? out->pos % PAGE : out->pos;
            if (!out->tape || (here && here + length + match <= PAGE && distance <= here + length)) {
                uint8_t *dst = (out->tape ? out->current : out->base) + here;
                if (!distance || distance > here + length)
                    return 0;
                if (length && !copy_literals(f, &lit, dst, length))
                    return 0;
                copy_match(dst + length, dst + length - distance, distance, match);
                advance(out, length + match);
            } else {
                if (length && !emit_literals(f, out, &lit, length))
                    return 0;
                if (!emit_paged_match(out, distance, match))
                    return 0;
            }
        }
    return b.left == 0 && emit_literals(f, out, &lit, lit.left);
}"#

private def fromDefaults := buildChecked nativeBuildFse (by
  rw [nativeBuildFse_eq]
  exact builtTableBound)

private def fromHeader := customChecked nativeReadFse (by
  rw [nativeReadFse_eq]
  exact readFse_bound)

private def sequenceTable (input : ByteArray) (mode alphabet maxLog defaultLog : Nat)
    (defaults : List Int) (prior : Option SeqTable) : Option (SeqTable × ByteArray) := do
  if mode = 3 then return (← prior, input)
  if mode = 2 then fromHeader input maxLog alphabet
  else if mode = 1 then
    let symbol ← le input 0 1
    guard (symbol < alphabet)
    return (rleTable symbol, input.extract 1 input.size)
  else
    return (← fromDefaults defaultLog defaults, input)

private theorem sequenceTable_eq {mode : Nat} (ok : mode < 4)
    (input : ByteArray) (alphabet maxLog defaultLog : Nat)
    (defaults : List Int) (prior : Option SeqTable) :
    sequenceTable input mode alphabet maxLog defaultLog defaults prior =
      seqTable seqOps wordRead input mode alphabet maxLog defaultLog defaults prior := by
  have h₁ : fromDefaults = seqBuild := buildChecked_eq nativeBuildFse_eq
  have h₂ : fromHeader = seqCustom wordRead := customChecked_eq nativeReadFse_eq
  unfold sequenceTable
  rw [h₁, h₂]
  have : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private def readCount (input : ByteArray) (head : Nat) : Option (Nat × Nat) := do
  if head ≥ 128 then
    let width := if head = 255 then 2 else 1
    let next ← le input 1 width
    let count := if head = 255 then 32512 + next else ((head - 128) <<< 8) + next
    return (count, 1 + width)
  return (head, 1)

private theorem readCount_eq (input : ByteArray) (head : Nat) :
    readCount input head = (if head < 128 then pure (head, 1)
      else if head = 255 then do pure (32512 + (← le input 1 2), 3)
      else do pure ((head - 128) * 256 + (← le input 1 1), 2)) := by
  by_cases small : head < 128
  · simp [readCount, small, Nat.not_le_of_lt small]
  · have wide := Nat.le_of_not_lt small
    by_cases high : head = 255 <;> simp [readCount, small, high, wide, Nat.shiftLeft_eq]

private def nativeHeader (input : ByteArray) (litCount limit : Nat) (prior : SeqState) :
    Option (Option SeqStream) := do
  guard (litCount ≤ limit)
  let head ← le input 0 1
  if head = 0 then
    guard (input.size = 1 ∧ 0 < litCount)
    return none
  let (count, pos) ← readCount input head
  let room := limit - litCount
  guard (0 < count ∧ count ≤ room / 3)
  let modes ← le input pos 1
  guard ((modes &&& 3) = 0)
  let (ll, tail) ← sequenceTable (input.extract (pos + 1) input.size)
    (modes >>> 6) 36 9 6 llDefault (prior.tables.map Tables.ll)
  let (off, tail) ← sequenceTable tail
    ((modes >>> 4) &&& 3) 32 8 5 ofDefault (prior.tables.map Tables.of)
  let (ml, tail) ← sequenceTable tail
    ((modes >>> 2) &&& 3) 53 9 6 mlDefault (prior.tables.map Tables.ml)
  let (l, o, m, left) ← wordThree tail (← startBits tail) 0 ll.log off.log ml.log
  return some ⟨tail, ⟨ll, off, ml⟩, ⟨l, o, m⟩, left, count⟩

private theorem mode_mod (m : Nat) : (m &&& 3) = m % 4 :=
  Nat.and_two_pow_sub_one_eq_mod m 2

private theorem word_initial (input : ByteArray) (left : Nat) (ll off ml : SeqTable) :
    wordThree input left 0 ll.log off.log ml.log =
      seqOps.fields wordRead input left ll.log off.log ml.log := by
  rw [wordThree_eq, wordRead_eq]
  · rfl
  · have := ll.logBound
    have := off.logBound
    have := ml.logBound
    omega

private theorem mode_byte {input pos m} (h : le input pos 1 = some m) : m < 256 := by
  simp [le, guard, little, Option.bind_eq_some_iff] at h
  rw [← h.2]
  exact UInt8.toNat_lt _

private theorem bind_eq {α β} (o : Option α) (f g : α → Option β)
    (same : ∀ a, o = some a → f a = g a) : o.bind f = o.bind g := by
  cases h : o with
  | none => rfl
  | some a => exact same a h

private theorem nativeHeader_eq (input : ByteArray) (litCount limit : Nat) (prior : SeqState) :
    nativeHeader input litCount limit prior = seqHeader seqOps wordRead input litCount limit prior := by
  simp only [nativeHeader, seqHeader, seqCount, readCount_eq, mode_mod, Nat.shiftRight_eq_div_pow,
    show 2^6 = 64 by decide, show 2^4 = 16 by decide, show 2^2 = 4 by decide, bind]
  apply bind_eq
  intro _ _
  apply bind_eq
  intro head _
  split
  · rfl
  apply bind_eq
  rintro ⟨count, pos⟩ _
  apply bind_eq
  intro _ _
  apply bind_eq
  intro modes got
  have mode := mode_byte got
  simp only [sequenceTable_eq (show modes / 64 < 4 by omega),
    sequenceTable_eq (show modes / 16 % 4 < 4 by omega),
    sequenceTable_eq (show modes / 4 % 4 < 4 by omega), word_initial]

/-- Extra bits come first in OF/ML/LL order. The next-state fields
use LL/ML/OF order and reuse the shifted word when 57 bits suffice. -/
private def nativeStep (input : ByteArray) (tables : Tables) (st : States)
    (left litLeft room : Nat) (recent : Recent) (n : Nat) : Option Command := do
  let l ← tables.ll.entries[st.ll]?
  let o ← tables.of.entries[st.of]?
  let m ← tables.ml.entries[st.ml]?
  guard (o.symbol ≤ 17)
  let mb ← mlBits[m.symbol]?
  let lb ← llBits[l.symbol]?
  let (x, y, z, left) ← wordThree input left 0 o.symbol mb lb
  let offset : Offset := ⟨(1 <<< o.symbol) + x, by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.add_pos_left (Nat.two_pow_pos _) _⟩
  let length := (← mlBase[m.symbol]?) + y
  let literals := (← llBase[l.symbol]?) + z
  let used := o.symbol + mb + lb
  guard (literals ≤ litLeft ∧ length ≤ room)
  let (st, left) ← if n = 0 then pure (st, left) else do
    let (a, b, c, left) ← wordThree input left used l.bits m.bits o.bits
    pure (⟨l.base + a, o.base + c, m.base + b⟩, left)
  let recent := resolve offset (literals == 0) recent
  guard (recent.first ≠ 0)
  return ⟨st, left, recent, ⟨literals, length, recent.first⟩⟩

private theorem word_eq (input : ByteArray) (left used a b c : Nat) (fits : a+b+c ≤ 57) :
    wordThree input left used a b c = seqOps.fields wordRead input left a b c := by
  rw [wordThree_eq _ _ _ _ _ _ fits, wordRead_eq]
  rfl

private theorem nativeStep_eq (input : ByteArray) (tables : Tables) (st : States)
    (left litLeft room : Nat) (recent : Recent) (n : Nat) :
    nativeStep input tables st left litLeft room recent n =
    seqStep seqOps wordRead input tables st left litLeft room recent n := by
  simp only [nativeStep, seqStep, bind]
  apply bind_eq
  intro l hl
  apply bind_eq
  intro o ho
  apply bind_eq
  intro m hm
  apply bind_eq
  intro _ allowed
  apply bind_eq
  intro mb hmb
  apply bind_eq
  intro lb hlb
  have mbBound : mb ≤ 16 :=
    (List.all_eq_true.mp (show mlBits.all (· ≤ 16) = true by decide) mb
      (List.mem_of_getElem? hmb) |> of_decide_eq_true)
  have lbBound : lb ≤ 16 :=
    (List.all_eq_true.mp (show llBits.all (· ≤ 16) = true by decide) lb
      (List.mem_of_getElem? hlb) |> of_decide_eq_true)
  have obBound : o.symbol ≤ 17 := by simpa [guard] using allowed
  have fields : l.bits + m.bits + o.bits ≤ 57 := by
    have := tables.ll.entryBound l (Array.mem_of_getElem? hl)
    have := tables.of.entryBound o (Array.mem_of_getElem? ho)
    have := tables.ml.entryBound m (Array.mem_of_getElem? hm)
    omega
  simp only [word_eq _ _ _ _ _ _ (show o.symbol + mb + lb ≤ 57 by omega),
    word_eq _ _ _ _ _ _ fields, Nat.shiftLeft_eq, Nat.one_mul]
  rfl

private def emitStep (copy : Copier) (pages : Placement) (lit out : Bytes) (i : Nat)
    (s : Sequence) : Option Bytes := do
  let here := if pages.isSome then out.size % 2048 else out.size
  let dst := out ++ lit.extract i (i + s.literals)
  if !pages.isSome || (here != 0 && here + s.literals + s.length ≤ 2048 &&
      s.distance ≤ here + s.literals) then
    guard (0 < s.distance ∧ s.distance ≤ here + s.literals)
    copy none dst s.distance s.length
  else
    copy pages dst s.distance s.length

private theorem wire_guard (pages : Placement) (out : Bytes) (d n : Nat) :
    wireCopy pages out d n = (do
      guard (0 < d ∧ d ≤ out.size ∧ (pages.isSome → d ≤ 16384 ∧ n ≤ 16384))
      if let some slot := pages then guard (checkBytes slot out.size d n)
      let bytes ← LZ4Block.copyMatch d n out.toList.reverse
      return bytes.reverse.toArray) := by rfl

private theorem emitStep_eq (pages : Placement) (lit out : Bytes) (i : Nat)
    (s : Sequence) (fits : i + s.literals ≤ lit.size) :
    emitStep bulkCopy pages lit out i s =
    bulkCopy pages (out ++ lit.extract i (i + s.literals)) s.distance s.length := by
  have size : (out ++ lit.extract i (i + s.literals)).size = out.size + s.literals := by
    rw [Array.size_append, Array.size_extract]
    omega
  rw [bulkCopy_eq]
  cases pages with
  | none =>
    by_cases ok : 0 < s.distance ∧ s.distance ≤ out.size + s.literals <;>
      simp [emitStep, wire_guard, size, guard, ok] <;> rfl
  | some slot =>
    simp only [emitStep, Option.isSome_some, if_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    split
    · rename_i good
      have window : s.distance ≤ 16384 ∧ s.length ≤ 16384 := by omega
      have src : s.distance ≤ out.size + s.literals := by omega
      have localOk : checkBytes slot (out.size + s.literals) s.distance s.length := by
        simp only [checkBytes, List.all_eq_true, List.mem_range]
        intro j hj
        exact (live_iff ..).2 (by intro k lo hi; omega)
      by_cases pos : 0 < s.distance <;>
        simp [wire_guard, size, guard, pos, src, window, localOk, good.2] <;> rfl
    · rfl

private theorem commandBounds {input tables st left litLeft room recent n cmd}
    (ok : seqStep seqOps wordRead input tables st left litLeft room recent n = some cmd) :
    cmd.step.literals ≤ litLeft ∧ 3 ≤ cmd.step.length ∧ cmd.step.length ≤ room := by
  have bases : ∀ i val : Nat, mlBase[i]? = some val → 3 ≤ val := by
    intro i val get
    exact of_decide_eq_true (List.all_eq_true.mp (show mlBase.all (3 ≤ ·) = true by decide)
      val (List.mem_of_getElem? get))
  simp [seqStep, seqOps, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m, get, _, _, fits, rest⟩ := ok
  have bound := bases _ m get
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_, rfl⟩ := rest
    exact ⟨fits.1, Nat.le_trans bound (Nat.le_add_right _ _), fits.2⟩
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_, _, _, _, _, _, rfl⟩ := rest
    exact ⟨fits.1, Nat.le_trans bound (Nat.le_add_right _ _), fits.2⟩

private theorem loop_acc (input : ByteArray) (tables : Tables) (st : States)
    (left litLeft room : Nat) (recent : Recent) (acc : List Sequence) (n : Nat) :
    seqLoop seqOps wordRead input tables st left litLeft room recent acc n = (do
      let (steps, state) ← seqLoop seqOps wordRead input tables st left litLeft room recent [] n
      return (acc.reverse ++ steps, state)) := by
  induction n generalizing st left litLeft room recent acc with
  | zero =>
    by_cases h : left = 0 <;> simp [seqLoop, guard, h] <;> rfl
  | succ n ih =>
    simp only [seqLoop, bind, Option.bind_assoc]
    apply bind_eq
    intro cmd _
    rw [ih _ _ _ _ _ (cmd.step :: acc), ih _ _ _ _ _ [cmd.step]]
    simp [List.reverse_cons, List.append_assoc, Option.bind_assoc]

private def nativeLoop (copy : Copier) (pages : Placement) (lit : Bytes)
    (input : ByteArray) (tables : Tables) (st : States)
    (left i room : Nat) (recent : Recent) (out : Bytes) :
    Nat → Option (List Sequence × SeqState × Bytes)
  | 0 => do
    guard (left = 0)
    return ([], ⟨some tables, recent⟩, out ++ lit.extract i lit.size)
  | n+1 => do
    let cmd ← nativeStep input tables st left (lit.size - i) room recent n
    let made ← emitStep copy pages lit out i cmd.step
    let (steps, finalState, result) ← nativeLoop copy pages lit input tables cmd.states cmd.left
      (i + cmd.step.literals) (room - cmd.step.length) cmd.recent made n
    return (cmd.step :: steps, finalState, result)

private theorem nativeLoop_eq (pages : Placement) (lit : Bytes)
    (input : ByteArray) (tables : Tables) (st : States)
    (left i room : Nat) (recent : Recent) (out : Bytes) (n : Nat) (fits : i ≤ lit.size) :
    nativeLoop bulkCopy pages lit input tables st left i room recent out n = (do
      let (steps, state) ← seqLoop seqOps wordRead input tables st left (lit.size - i)
        room recent [] n
      let made ← render bulkCopy pages lit out i steps
      return (steps, state, made)) := by
  induction n generalizing st left i room recent out with
  | zero =>
    by_cases h : left = 0 <;> simp [seqLoop, nativeLoop, render, guard, h] <;> rfl
  | succ n ih =>
    simp only [nativeLoop, nativeStep_eq, seqLoop, bind, Option.bind_assoc]
    apply bind_eq
    intro cmd read
    have cap := (commandBounds read).1
    have advance : i + cmd.step.literals ≤ lit.size := by omega
    rw [emitStep_eq _ _ _ _ _ advance, loop_acc]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      bind, pure, Option.bind_assoc, Option.bind_some, render]
    cases head : bulkCopy pages (out ++ lit.extract i (i + cmd.step.literals))
        cmd.step.distance cmd.step.length with
    | none =>
      cases seqLoop seqOps wordRead input tables cmd.states cmd.left
        (lit.size - i - cmd.step.literals) (room - cmd.step.length) cmd.recent [] n <;> rfl
    | some made =>
      simp only [Option.bind_some]
      rw [ih _ _ _ _ _ _ advance, ← Nat.sub_sub]
      simp [Option.bind_assoc]

/-- Interpret the part of compressed_block after read_literals. The
literal cursor points to the next unused byte of the reconstructed
stream. The C implementation supplies that stream on demand. -/
def nativeSequencesWith (copy : Copier) (pages : Placement) (out : Bytes)
    (lit input : ByteArray) (limit : Nat) (prior : SeqState) :
    Option (List Sequence × SeqState × Bytes) := do
  let some stream ← nativeHeader input lit.size limit prior |
    return ([], prior, out ++ lit.data)
  nativeLoop copy pages lit.data stream.input stream.tables stream.states stream.left 0
    (limit - lit.size) prior.recent out stream.count

/-- Parsing, immediate copying and repeat state updates commute with
delaying all output until the end of a successfully parsed section.
Any failed read or copy rejects the whole block on either path. -/
private theorem fused_eq (pages : Placement) (out : Bytes) (lit input : ByteArray)
    (limit : Nat) (prior : SeqState) :
    nativeSequencesWith bulkCopy pages out lit input limit prior = (do
      let (steps, state) ← readSequences wordRead input lit.size limit prior
      let made ← render bulkCopy pages lit.data out 0 steps
      return (steps, state, made)) := by
  simp only [nativeSequencesWith, nativeHeader_eq, readSequences, readSequencesWith, bind,
    Option.bind_assoc]
  apply bind_eq
  rintro (_|stream) _
  · simp only [render, pure, Option.bind_some, Array.extract_size]
  · simp [nativeLoop_eq _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]

/-- The source declarations fix the mode dispatch, count and field
order, refill boundary and immediate execution of each command. -/
theorem nativeSequences_source :
    z16Function! "sequence_table" = sequence_table_decl ∧
    z16Function! "compressed_block" = compressed_block_decl ∧
    ∀ pages out lit input limit prior,
      nativeSequencesWith bulkCopy pages out lit input limit prior = (do
        let (steps, state) ← readSequences wordRead input lit.size limit prior
        let made ← render bulkCopy pages lit.data out 0 steps
        return (steps, state, made)) :=
  ⟨rfl, rfl, fused_eq⟩

theorem nativeSequences_eq (pages : Placement) (out : Bytes) (lit input : ByteArray)
    (limit : Nat) (prior : SeqState) :
    nativeSequencesWith bulkCopy pages out lit input limit prior = (do
      let (steps, state) ← readSequences wordRead input lit.size limit prior
      let made ← render bulkCopy pages lit.data out 0 steps
      return (steps, state, made)) :=
  nativeSequences_source.2.2 pages out lit input limit prior

private theorem seqBudget {input litCount limit prior stream}
    (ok : seqHeader seqOps wordRead input litCount limit prior = some stream) :
    litCount ≤ limit ∧ match stream with
    | none => 0 < litCount
    | some s => 0 < s.count ∧ s.count ≤ (limit - litCount) / 3 := by
  simp [seqHeader, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨fit, head, _, tail⟩ := ok
  refine ⟨fit, ?_⟩
  split at tail
  · simp [Option.bind_eq_some_iff] at tail
    obtain ⟨⟨_, positive⟩, rfl⟩ := tail
    exact Nat.pos_of_ne_zero positive
  · simp [Option.bind_eq_some_iff] at tail
    obtain ⟨count, _, _, bounded, rest⟩ := tail
    grind

private theorem copyBounds {pages out d n made}
    (copied : bulkCopy pages out d n = some made) :
    (0 < d ∧ d ≤ out.size ∧ (pages.isSome → d ≤ 16384 ∧ n ≤ 16384)) ∧
    made.size = out.size + n := by
  rw [bulkCopy_eq] at copied
  refine ⟨?_, arrayCopy_size (by rw [arrayCopy_eq]; exact copied)⟩
  rw [wire_guard] at copied
  simp [guard, Option.bind_eq_some_iff] at copied
  exact copied.1

private theorem loopComplete {pages lit input tables st left i room recent out
    n steps state made}
    (reads : seqLoop seqOps wordRead input tables st left (lit.size - i) room recent [] n =
      some (steps, state))
    (copied : render bulkCopy pages lit out i steps = some made)
    (fits : i ≤ lit.size) (window : Nat)
    (valid : if pages.isSome then window = 16384 else out.size + (lit.size - i) + room ≤ window) :
    steps.length = n ∧
      (sequences window out.size (lit.size - i) room steps steps.length).complete := by
  induction n generalizing st left i room recent out steps state made with
  | zero =>
    simp [seqLoop, guard, Option.bind_eq_some_iff] at reads
    obtain ⟨_, rfl, _⟩ := reads
    simp [sequences]
  | succ n ih =>
    rw [seqLoop] at reads
    simp only [bind, Option.bind_eq_some_iff] at reads
    obtain ⟨cmd, cm, reads⟩ := reads
    have ⟨litOk, matchLow, matchHi⟩ := commandBounds cm
    rw [loop_acc] at reads
    simp [Option.bind_eq_some_iff] at reads
    obtain ⟨rest, reads', rfl⟩ := reads
    simp only [render, bind, Option.bind_eq_some_iff] at copied
    obtain ⟨next, copy, copied⟩ := copied
    obtain ⟨⟨distLo, distHi, paged⟩, size⟩ := copyBounds copy
    simp only [Array.size_append, Array.size_extract] at distHi size
    rw [Nat.add_assoc] at size
    have off : next.size = out.size + (cmd.step.literals + cmd.step.length) := by omega
    have bound : cmd.step.distance ≤ window := by split at valid <;> grind
    have go : if pages.isSome then window = 16384 else
        next.size + (lit.size - (i + cmd.step.literals)) + (room - cmd.step.length) ≤ window := by
      split at valid <;> grind
    rw [Nat.sub_sub] at reads'
    have tail := ih reads' copied (by omega) go
    rw [off, ← Nat.sub_sub] at tail
    simp only [List.length_cons, Nat.succ.injEq, sequences]
    split
    · omega
    split
    · omega
    exact tail

/-- No second accounting pass is needed by the C implementation.
Every successful loop already enforces the count, match and history
conditions checked by the specification's block report. -/
theorem nativeSequences_complete {pages out lit input limit prior steps state made}
    (ok : nativeSequencesWith bulkCopy pages out lit input limit prior = some (steps, state, made))
    (window : Nat) (valid : if pages.isSome then window = 16384 else out.size + limit ≤ window) :
    let r := block window out.size limit ⟨lit.size, steps.length, steps⟩
    r.complete ∧ made.size = out.size + r.written := by
  rw [nativeSequences_eq] at ok
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨steps₁, state₁, parsed, made₁, copy, _, _, _⟩ := ok
  subst steps₁ state₁ made₁
  have array : render arrayCopy pages lit.data out 0 steps = some made := by
    rw [arrayCopy_eq, ← bulkCopy_eq]
    exact copy
  let b : Decoded := ⟨lit.data, steps, false, {}⟩
  suffices done : (block window out.size limit b.trace).complete from
    ⟨done, block_size (b := b) array window limit done⟩
  simp only [readSequences, readSequencesWith, bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨stream, header, reads⟩ := parsed
  obtain ⟨fit, budget⟩ := seqBudget header
  cases stream with
  | none =>
    change some ([], prior) = some (steps, state) at reads
    cases reads
    simp only [block, Decoded.trace, b, ByteArray.size_data, List.length_nil]
    have : 0 < lit.size := budget
    split
    · omega
    · rfl
  | some stream =>
    have room : if pages.isSome then window = 16384 else
        out.size + (lit.data.size - 0) + (limit - lit.size) ≤ window := by
      simp only [ByteArray.size_data]
      split at valid <;> grind
    have ⟨len, done⟩ := loopComplete (lit := lit.data) (i := 0) (room := limit - lit.size)
      (input := stream.input) (tables := stream.tables) (st := stream.states)
      (left := stream.left) (recent := prior.recent) (n := stream.count)
      (state := state) reads copy (by omega) window room
    have bound : 0 < stream.count ∧ stream.count ≤ (limit - lit.size) / 3 := budget
    unfold block
    split
    · rename_i bad
      simp only [Decoded.trace, b, ByteArray.size_data] at bad
      omega
    exact done

end RegScript.Zstd
