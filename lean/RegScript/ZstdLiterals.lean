import RegScript.ZstdNativeEntropy
import RegScript.ZstdSource

/-! Literal streams in `z16.c`. The C reader retains up to four cursors
and the sequence or page loop chooses how many bytes to copy at a time.
The cursor invariant below quantifies over all such requests. -/
namespace RegScript.Zstd
namespace LiteralSource

theorem read_literals_source : z16Function! "read_literals" =
    r#"static _Bool read_literals(Frame *f, Input *in, unsigned int limit, Literals *lit) {
    if (!in->n)
        return 0;
    unsigned int format = (in->p[0] >> 2) & 3;
    lit->kind = in->p[0] & 3;
    if (lit->kind <= 1) {
        unsigned int bytes = (format & 1) ? (format + 3) / 2 : 1;
        const uint8_t *p = take(in, bytes);
        if (!p)
            return 0;
        lit->left = bytes == 1 ? p[0] >> 3 : le16(p) >> 4;
        if (bytes == 3)
            lit->left |= (unsigned int)p[2] << 12;
        if (lit->left > limit)
            return 0;
        lit->plain = take(in, lit->kind ? 1 : lit->left);
        return lit->plain != ((void *)0);
    }
    unsigned int bytes = format < 2 ? 3 : format + 2;
    unsigned int width = 4 * bytes - 2;
    const uint8_t *p = take(in, bytes);
    if (!p)
        return 0;
    uint64_t sizes = le16(p) | ((uint64_t)p[2] << 16);
    if (bytes >= 4)
        sizes |= (uint64_t)p[3] << 24;
    if (bytes == 5)
        sizes |= (uint64_t)p[4] << 32;
    lit->left = (unsigned int)(sizes >> 4) & ((1U << width) - 1);
    if (!lit->left || lit->left > limit)
        return 0;
    size_t size = sizes >> (width + 4);
    Input payload = {take(in, size), size};
    if (!payload.p)
        return 0;
    if (lit->kind == 2 && !read_huffman(&payload, f->work->huffman, &f->huff_log))
        return 0;
    if (!f->huff_log)
        return 0;
    lit->stream = 0;
    if (!format) {
        lit->available = lit->segment = lit->left;
        return start_bits(lit->streams, payload);
    }
    const uint8_t *jump = take(&payload, 6);
    if (!jump || lit->left < 6)
        return 0;
    lit->available = lit->segment = (lit->left + 3) / 4;
    for (unsigned int i = 0; i < 3; ++i) {
        unsigned int n = le16(jump + 2 * i);
        Input part = {take(&payload, n), n};
        if (!part.p || !start_bits(&lit->streams[i], part))
            return 0;
    }
    return start_bits(&lit->streams[3], payload) && (lit->left > 3 * lit->segment || !lit->streams[3].left);
}"# := rfl

theorem copy_literals_source : z16Function! "copy_literals" =
    r#"static inline _Bool copy_literals(const Frame *f, Literals *lit, uint8_t *dst, unsigned int n) __attribute__((always_inline)) {
    if (lit->kind == 0) {
        if (n == 1)
            *dst = *lit->plain;
        else
            memcpy(dst, lit->plain, n);
        lit->plain += n;
        lit->left -= n;
    } else if (lit->kind == 1) {
        memset(dst, *lit->plain, n);
        lit->left -= n;
    } else {
        while (n)
            {
                Bits *b = &lit->streams[lit->stream];
                unsigned int count = smaller(n, lit->available);
                lit->available -= count;
                lit->left -= count;
                n -= count;
                while (count)
                    {
                        uint64_t word = look(b);
                        unsigned int used = 0, chunk = smaller(5, count);
                        count -= chunk;
                        while (chunk--)
                            {
                                uint16_t entry = f->work->huffman[word >> (64 - f->huff_log)];
                                *dst++ = (uint8_t)(entry >> 8);
                                unsigned int width = entry & 255;
                                word <<= width;
                                used += width;
                            }
                        if (used > b->left)
                            return 0;
                        b->left -= used;
                    }
                if (!lit->available) {
                    if (b->left)
                        return 0;
                    ++lit->stream;
                    lit->available = smaller(lit->segment, lit->left);
                }
            }
    }
    return 1;
}"# := rfl

-- The plain pointer advances on a raw copy and stays fixed for a run.
-- Each Huffman stream owns its own reverse bit cursor.
inductive Source where
  | plain (bytes : ByteArray) (offset : Nat)
  | repeated (value : UInt8)
  | coded (lookup : Nat → Option Code) (log : Nat) (input : ByteArray) (left : Nat)

structure Segment where
  source : Source
  available : Nat

def read (s : Source) (out : ByteArray) (n : Nat) : Option (Source × ByteArray) := do
  match s with
  | .plain bytes i => return (.plain bytes (i+n), out ++ bytes.extract i (i+n))
  | .repeated v => return (s, out ++ ByteArray.mk (Array.replicate n v))
  | .coded lookup log input left =>
    guard (log ≤ 11)
    let (left, out) ← grouped lookup log input left out n
    return (.coded lookup log input left, out)

def finished : Source → Bool
  | .coded _ _ _ left => left == 0
  | _ => true

private theorem replicate_add (a b : Nat) (v : UInt8) :
    ByteArray.mk (Array.replicate (a+b) v) =
      ByteArray.mk (Array.replicate a v) ++ ByteArray.mk (Array.replicate b v) := by
  apply ByteArray.ext
  simp

theorem read_append (s : Source) (out : ByteArray) (a b : Nat) :
    read s out (a+b) = (do
      let (s, out) ← read s out a
      read s out b) := by
  cases s with
  | plain bytes i =>
    simp [read, ByteArray.append_assoc, ← Nat.add_assoc,
      ByteArray.extract_append_extract, Nat.min_eq_left, Nat.max_eq_right]
  | repeated v => simp [read, replicate_add, ByteArray.append_assoc]
  | coded lookup log input left =>
    by_cases ok : log ≤ 11
    · simp only [read, guard, if_pos ok, grouped_eq _ _ _ _ _ _ ok,
        scalar_append, bind, pure, Option.bind_some, Option.bind_assoc]
    · simp [read, guard, ok]
      rfl

def remaining (segments : List Segment) := (segments.map Segment.available).sum

/-- Decode all still available symbols and require exact stream ends. -/
def drain (out : ByteArray) : List Segment → Option ByteArray
  | [] => some out
  | s :: ss => do
    let (cursor, out) ← read s.source out s.available
    guard (finished cursor)
    drain out ss

/-- Copy one request, switching cursors at each segment boundary.
Zero-count segments are checked too, including the empty fourth
stream when three full segments already supply all the literals. -/
def copy (out : ByteArray) (n : Nat) : List Segment → Option (ByteArray × List Segment)
  | [] => if n = 0 then some (out, []) else none
  | s :: ss => do
    let count := min n s.available
    let (cursor, out) ← read s.source out count
    if count < s.available then return (out, ⟨cursor, s.available - count⟩ :: ss)
    guard (finished cursor)
    copy out (n - count) ss

theorem copy_remaining {out n ss more rest}
    (ok : copy out n ss = some (more, rest)) : n + remaining rest = remaining ss := by
  induction ss generalizing out n with
  | nil =>
    simp [copy] at ok
    obtain ⟨rfl, _, rfl⟩ := ok
    rfl
  | cons s ss ih =>
    simp only [copy, bind, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨⟨cursor, data⟩, _, h⟩
    split at h
    · simp at h
      obtain ⟨_, rfl⟩ := h
      simp [remaining]
      omega
    · simp [guard, Option.bind_eq_some_iff] at h
      have step := ih h.2
      simp [remaining] at *
      omega

theorem copy_drain (out : ByteArray) (n : Nat) (ss : List Segment)
    (fits : n ≤ remaining ss) :
    (do let (data, rest) ← copy out n ss; drain data rest) = drain out ss := by
  induction ss generalizing out n with
  | nil =>
    simp [remaining] at fits
    simp [copy, drain, fits]
  | cons s ss ih =>
    simp only [remaining, List.map_cons, List.sum_cons] at fits
    by_cases small : n < s.available
    · rw [copy, drain, Nat.min_eq_left (by omega), show s.available = n + (s.available - n) by omega]
      rw [read_append]
      simp only [bind, Option.bind_assoc]
      cases read s.source out n with
      | none => rfl
      | some result =>
        obtain ⟨cur, data⟩ := result
        simp [show n < n + (s.available - n) by omega, drain, Nat.add_sub_cancel_left]
    · rw [copy, drain, Nat.min_eq_right (by omega)]
      simp only [bind, Option.bind_assoc, Nat.lt_irrefl, ↓reduceIte]
      have step := ih (n := n - s.available) (fits := by unfold remaining; omega)
      simp only [bind] at step
      simp only [step]

/-- The caller may split requests at sequence boundaries, at 2 KiB page
boundaries or at both. The final emit copies any trailing literals. -/
def requests (out : ByteArray) (ss : List Segment) : List Nat → Option ByteArray
  | [] => drain out ss
  | n :: ns => do
    let (out, pending) ← copy out n ss
    requests out pending ns

theorem requests_eq (out : ByteArray) (ss : List Segment) (ns : List Nat)
    (fits : ns.sum ≤ remaining ss) : requests out ss ns = drain out ss := by
  induction ns generalizing out ss with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons] at fits
    rw [requests, ← copy_drain out n ss (by omega)]
    cases step : copy out n ss with
    | none => rfl
    | some pair =>
      obtain ⟨data, rest⟩ := pair
      exact ih data rest (by have := copy_remaining step; omega)


private def stream (tree : Huffman) (input : ByteArray) (left n : Nat) : Segment :=
  ⟨.coded (prepareTable tree.runs) tree.log input left, n⟩

private theorem drain_stream (tree : Huffman) (input : ByteArray) (left n : Nat)
    (out : ByteArray) (ss : List Segment) :
    drain out (stream tree input left n :: ss) = (do
      let out ← decodeStream grouped (prepareTable tree.runs) tree.log input left out n
      drain out ss) := by
  simp [drain, stream, read, finished, decodeStream, bind, Option.bind_assoc, guard]

private def parts (tree : Huffman) (input : ByteArray) (count segment offset : Nat) :
    List Nat → Option (List Segment)
  | [] => do
    let tail := input.extract offset input.size
    let left ← startBits tail
    guard (3 * segment < count ∨ left = 0)
    return [stream tree tail left (count - 3 * segment)]
  | i :: is => do
    let n ← le input (2 * i) 2
    let part ← slice input offset n
    let left ← startBits part
    return stream tree part left segment :: (← parts tree input count segment (offset + n) is)

private def streams (tree : Huffman) (input : ByteArray) (count : Nat)
    (four : Bool) : Option (List Segment) := do
  if !four then return [stream tree input (← startBits input) count]
  guard (6 ≤ count)
  parts tree input count ((count + 3) / 4) 6 [0, 1, 2]

private def runParts (tree : Huffman) (input : ByteArray) (count segment initial : Nat)
    (bytes : ByteArray) (indices : List Nat) : Option ByteArray := do
  let decode := decodeStream grouped (prepareTable tree.runs) tree.log
  let mut offset := initial
  let mut out := bytes
  for i in indices do
    let size ← le input (2 * i) 2
    let part ← slice input offset size
    out ← decode part (← startBits part) out segment
    offset := offset + size
  let tail := input.extract offset input.size
  decode tail (← startBits tail) out (count - 3 * segment)

private theorem parts_eq (tree : Huffman) (input : ByteArray) (count segment offset : Nat)
    (out : ByteArray) (is : List Nat) :
    (parts tree input count segment offset is).bind (drain out) =
    runParts tree input count segment offset out is := by
  induction is generalizing offset out with
  | nil =>
    simp [parts, runParts, Option.bind_assoc, drain_stream]
    apply congrArg
    funext left
    by_cases good : 3 * segment < count ∨ left = 0
    · simp [guard, good, drain]
    · have neg : left ≠ 0 := by omega
      rw [decodeStream_eq]
      by_cases valid : tree.log ≤ 11 <;> simp [guard, valid, show count - 3 * segment = 0 by omega,
        show ¬3 * segment < count by omega, decodeStream, scalar, neg] <;> rfl
  | cons i is ih =>
    have swap (p : Nat) (x : Option ByteArray) :
        ((parts tree input count segment p is).bind fun ss =>
           x.bind (fun out => drain out ss)) =
          x.bind (fun out => runParts tree input count segment p out is) := by
      cases x with
      | some data => exact ih p data
      | none => cases parts tree input count segment p is <;> rfl
    simp [parts, runParts, Option.bind_assoc, drain_stream, swap]

private theorem streams_eq (tree : Huffman) (input : ByteArray) (count : Nat)
    (four : Bool) :
    ((streams tree input count four).bind (drain .empty)) =
      decodeHuffman prepareTable (decodeStream grouped) tree input count four := by
  cases four with
  | false =>
    simp [streams, decodeHuffman, Option.bind_assoc, drain_stream]
    simp [drain]
  | true =>
    simp [streams, decodeHuffman, Option.bind_assoc, parts_eq, runParts,
      show List.range' 0 3 = [0, 1, 2] by decide]

/-- Append one header byte at bit 16, 24 or 32. The already loaded
low part cannot have any bits set above that position. -/
private theorem appendByte (input : ByteArray) (n : Nat) :
    little input 0 n ||| (byteAt input n <<< (8*n)) = little input 0 (n+1) := by
  have lo : little input 0 n < 2^(8*n) := by rw [little_eq]; exact bitRead_bound ..
  have one := little_eq input n 1
  simp [little] at one
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lo, Nat.shiftLeft_eq,
    Nat.add_comm, Nat.mul_comm, little_eq, little_eq, Nat.mul_succ, bitRead_add]
  simp [one]

private def rawCount (input : ByteArray) (n : Nat) : Nat :=
  if n = 1 then byteAt input 0 >>> 3
  else
    let low := little input 0 2 >>> 4
    if n = 3 then low ||| (byteAt input 2 <<< 12) else low

private theorem rawCount_eq (input : ByteArray) (n : Nat) (bytes : 1 ≤ n ∧ n ≤ 3) :
    rawCount input n = little input 0 n / (if n = 1 then 8 else 16) := by
  have lo : little input 0 2 < 65536 := by rw [little_eq]; exact bitRead_bound ..
  have trunc : little input 0 2 >>> 4 < 2^12 := by rw [Nat.shiftRight_eq_div_pow]; omega
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · simp [rawCount, little, Nat.shiftRight_eq_div_pow]
  · simp [rawCount, Nat.shiftRight_eq_div_pow]
  · simp only [rawCount, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt trunc, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, ← appendByte input 2, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (show little input 0 2 < 2^(8*2) from lo), Nat.shiftLeft_eq]
    omega

private def sizes (input : ByteArray) (n : Nat) :=
  let s := little input 0 2 ||| (byteAt input 2 <<< 16)
  let s := if 4 ≤ n then s ||| (byteAt input 3 <<< 24) else s
  if n = 5 then s ||| (byteAt input 4 <<< 32) else s

private theorem sizes_eq (input : ByteArray) (n : Nat) (bytes : 3 ≤ n ∧ n ≤ 5) :
    sizes input n = little input 0 n := by
  obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  · exact appendByte input 2
  · simp only [sizes, if_pos (Nat.le_refl 4), show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
    rw [show little input 0 2 ||| (byteAt input 2 <<< 16) = little input 0 3 from appendByte ..]
    exact appendByte input 3
  · simp only [sizes, if_pos (show 4 ≤ 5 by decide), ↓reduceIte]
    rw [show little input 0 2 ||| (byteAt input 2 <<< 16) = little input 0 3 from appendByte ..,
      show little input 0 3 ||| (byteAt input 3 <<< 24) = little input 0 4 from appendByte ..]
    exact appendByte input 4

def load (input : ByteArray) (limit : Nat) (prior : Option Huffman) :
    Option (List Segment × Option Huffman × ByteArray) := do
  let first ← le input 0 1
  let format := (first >>> 2) &&& 3
  let kind := first &&& 3
  if kind ≤ 1 then
    let bytes := if format &&& 1 = 0 then 1 else (format + 3) / 2
    guard (bytes ≤ input.size)
    let count := rawCount input bytes
    guard (count ≤ limit)
    if kind = 0 then
      guard (bytes + count ≤ input.size)
      return ([⟨.plain input bytes, count⟩], prior, input.extract (bytes + count) input.size)
    let value ← input[bytes]?
    return ([⟨.repeated value, count⟩], prior, input.extract (bytes + 1) input.size)
  let bytes := if format < 2 then 3 else format + 2
  let width := 4 * bytes - 2
  guard (bytes ≤ input.size)
  let header := sizes input bytes
  let count := (header >>> 4) &&& (2 ^ width - 1)
  guard (0 < count ∧ count ≤ limit)
  let size := header >>> (width + 4)
  let payload ← slice input bytes size
  -- A missing prior table is the C frame's zero huff_log sentinel.
  let (tree, data) ← if kind = 2 then nativeReadHuffman payload else prior.map (·, payload)
  let cursors ← streams tree data count (format != 0)
  return (cursors, some tree, input.extract (bytes + size) input.size)

def eager (input : ByteArray) (limit : Nat) (prior : Option Huffman) :
    Option (ByteArray × Option Huffman × ByteArray) := do
  let (cursors, tree, tail) ← load input limit prior
  return (← drain .empty cursors, tree, tail)

private theorem andThree (n : Nat) : n &&& 3 = n % 4 :=
  Nat.and_two_pow_sub_one_eq_mod n 2

private theorem andOne (n : Nat) : n &&& 1 = n % 2 :=
  Nat.and_two_pow_sub_one_eq_mod n 1

theorem eager_eq : eager = readLiterals wordRead := by
  funext input limit prior
  unfold eager load readLiterals readLiteralsWith
  simp only [bind, Option.bind_assoc, Nat.shiftRight_eq_div_pow,
    andThree, andOne, Nat.and_two_pow_sub_one_eq_mod, nativeReadHuffman_eq]
  apply congrArg
  funext first
  have raw : 1 ≤ (if first / 4 % 4 % 2 = 0 then 1 else (first / 4 % 4 + 3) / 2) ∧
      (if first / 4 % 4 % 2 = 0 then 1 else (first / 4 % 4 + 3) / 2) ≤ 3 := by split <;> omega
  have compressed : 3 ≤ (if first / 4 % 4 < 2 then 3 else first / 4 % 4 + 2) ∧
      (if first / 4 % 4 < 2 then 3 else first / 4 % 4 + 2) ≤ 5 := by split <;> omega
  split
  · rw [rawCount_eq _ _ raw]
    by_cases just : first % 4 = 0 <;>
      simp [just, le, slice, Option.bind_assoc, drain, read, finished, guard]
  · rw [sizes_eq _ _ compressed]
    by_cases new : first % 4 = 2 <;>
      simp [new, le, Option.bind_assoc, ← streams_eq]


private theorem requests_bound {ns : List Nat} {ss : List Segment} {out result}
    (ok : requests out ss ns = some result) : ns.sum ≤ remaining ss := by
  induction ns generalizing out ss with
  | nil => simp
  | cons n ns ih =>
    simp only [requests, bind, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨⟨data, rest⟩, copied, tail⟩
    rw [List.sum_cons, ← copy_remaining copied]
    exact Nat.add_le_add_left (ih tail) n

private theorem requests_finish (out : ByteArray) (ss : List Segment) (ns : List Nat) :
    requests out ss ns = if ns.sum ≤ remaining ss then drain out ss else none := by
  split
  · apply requests_eq; assumption
  · cases ret : requests out ss ns with
    | none => rfl
    | some result => exact False.elim (by have := requests_bound ret; contradiction)

private def backed (s : Segment) : Prop :=
  ∀ input offset, s.source = .plain input offset → offset + s.available ≤ input.size

private theorem scalar_size {lookup log input left out n after bytes}
    (ok : scalar lookup log input left out n = some (after, bytes)) :
    bytes.size = out.size + n := by
  induction n generalizing left out with
  | zero => simp [scalar] at ok; simp [ok.2]
  | succ n ih =>
    simp only [scalar, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨c, _, success⟩ := ok
    split at success <;> try contradiction
    rw [ih success, ByteArray.size_push]
    omega

private theorem read_size {s : Segment} {out cursor bytes} (valid : backed s)
    (ok : read s.source out s.available = some (cursor, bytes)) :
    bytes.size = out.size + s.available := by
  cases src : s.source with
  | plain input i =>
    have bound := valid input i src
    simp [src, read] at ok
    rw [← ok.2]
    simp
    omega
  | repeated value =>
    simp [src, read] at ok
    rw [← ok.2]
    rw [ByteArray.size_append, ← ByteArray.size_data (a := ⟨Array.replicate s.available value⟩)]
    simp
  | coded lookup log input left =>
    simp [src, read, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨limit, l, step, _⟩ := ok
    rw [grouped_eq _ _ _ _ _ _ limit] at step
    exact scalar_size step

private theorem drain_size {out ss result} (valid : ∀ s ∈ ss, backed s)
    (ok : drain out ss = some result) :
    result.size = out.size + remaining ss := by
  induction ss generalizing out with
  | nil => simp [drain] at ok; simp [ok, remaining]
  | cons s ss ih =>
    simp [drain, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨cursor, data, step, _, rest⟩ := ok
    simp at valid
    rw [ih valid.2 rest, read_size valid.1 step, Nat.add_assoc]
    rfl

private theorem parts_backed {tree input count n offset is ss}
    (ok : parts tree input count n offset is = some ss) : ∀ s ∈ ss, backed s := by
  induction is generalizing offset ss with
  | nil =>
    simp [parts, guard, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨_, _, _, rfl⟩
    simp [stream, backed]
  | cons i is ih =>
    simp [parts, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨_, _, _, _, _, _, _, rest, rfl⟩
    simp [stream, backed] at *
    exact ih rest

private theorem streams_backed {tree input count four ss}
    (ok : streams tree input count four = some ss) : ∀ s ∈ ss, backed s := by
  cases four with
  | false =>
    simp [streams, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨_, _, rfl⟩
    simp [stream, backed]
  | true =>
    simp [streams, guard, Option.bind_eq_some_iff] at ok
    exact parts_backed ok.2

private theorem load_backed {input limit prior ss tree tail}
    (ok : load input limit prior = some (ss, tree, tail)) : ∀ s ∈ ss, backed s := by
  simp only [load, bind, Option.bind_eq_some_iff] at ok
  rcases ok with ⟨first, _, rest⟩
  split at rest
  · by_cases raw : first &&& 3 = 0
    · simp [guard, Option.bind_eq_some_iff, raw] at rest
      rcases rest with ⟨_, _, bound, rfl, _⟩
      simpa [backed] using bound
    · simp [guard, Option.bind_eq_some_iff, raw] at rest
      rcases rest with ⟨_, _, _, _, rfl, _⟩
      simp [backed]
  · by_cases new : first &&& 3 = 2 <;> simp [guard, Option.bind_eq_some_iff, new] at rest
      <;> rcases rest with ⟨_, _, _, _, _, _, _, _, ok, rfl, _⟩
      <;> exact streams_backed ok

end LiteralSource

open LiteralSource

/-- A demand plan is any list of requests whose sum fits the literal
section. As in compressed_block, a final emit copies the remainder. -/
def nativeLiteralRequests (plan : Nat → List Nat) (input : ByteArray) (limit : Nat)
    (prior : Option Huffman) : Option (ByteArray × Option Huffman × ByteArray) := do
  let (cursors, tree, tail) ← load input limit prior
  let bytes ← requests .empty cursors (plan (remaining cursors))
  return (bytes, tree, tail)

theorem nativeReadLiterals_splits (plan : Nat → List Nat)
    (fits : ∀ n, (plan n).sum ≤ n) : nativeLiteralRequests plan = readLiterals wordRead := by
  funext input limit prior
  rw [← eager_eq]
  unfold nativeLiteralRequests eager
  cases load input limit prior with
  | none => rfl
  | some block =>
    obtain ⟨ss, tree, tail⟩ := block
    simp only [bind, Option.bind_some, requests_eq _ _ _ (fits (remaining ss))]

/-- Request the complete section at once. The split theorem also covers
the C sequence and page loops requesting smaller pieces. -/
def nativeReadLiterals := nativeLiteralRequests (fun n => [n])

theorem nativeReadLiterals_eq : nativeReadLiterals = readLiterals wordRead :=
  nativeReadLiterals_splits _ (by simp)

/-- Any fixed list of sequence and page requests also detects the same
overrun as checking the declared literal count before emission. -/
theorem nativeReadLiterals_requests (ns : List Nat) (input : ByteArray) (limit : Nat)
    (prior : Option Huffman) :
    nativeLiteralRequests (fun _ => ns) input limit prior = (do
      let (bytes, tree, tail) ← readLiterals wordRead input limit prior
      guard (ns.sum ≤ bytes.size)
      return (bytes, tree, tail)) := by
  rw [← eager_eq]
  unfold nativeLiteralRequests eager
  cases parsed : load input limit prior with
  | none => rfl
  | some block =>
    obtain ⟨ss, tree, tail⟩ := block
    cases done : drain .empty ss with
    | none =>
      simp [requests_finish, done]
    | some bytes =>
      have len := drain_size (load_backed parsed) done
      simp at len
      by_cases fits : ns.sum ≤ remaining ss <;>
        simp [requests_finish, done, len, fits, guard] <;> rfl

-- Cross two cursor boundaries, include a zero-byte request, and end
-- with a fourth stream containing only its marker.
private def splitExample (ns : List Nat) (endByte : UInt8) :=
  nativeLiteralRequests (fun _ => ns)
    ⟨#[0x66, 0, 3, 0x80, 0x10, 1, 0, 1, 0, 1, 0, 4, 4, 4, endByte, 0]⟩ 6 none

#guard (splitExample [1, 0, 4, 1] 1).map (fun (b, _, _) => b.data) == some #[0,0,0,0,0,0]
#guard (splitExample [1, 4, 2] 1).isNone && (splitExample [1, 4, 1] 2).isNone

end RegScript.Zstd
