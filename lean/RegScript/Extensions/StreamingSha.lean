import RegScript.Hash
import RegScript.Transaction

/-! A bounded SHA-256 continuation carried entirely in a register.
The counter includes the pending bytes, which have yet to reach the
compression function. No block boundary is required between calls. -/
namespace RegScript.Extensions.StreamingSha

abbrev Words := Sha256Core.State UInt32

structure State where
  words : Words
  count : Nat
  pending : Bytes

def initial : State := ⟨Sha256Frame.initial, 0, []⟩

def encode (s : State) : Bytes :=
  Sha256Frame.digestBytes s.words ++ Host.le 8 s.count ++ s.pending

def valid (s : State) : Prop :=
  s.count < 2^61 ∧ s.pending.length = s.count % 64

instance (s : State) : Decidable (valid s) := by unfold valid; infer_instance

private abbrev step (s : Words) (w : Vector UInt32 16) :=
  Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray

private def block (xs : Bytes) (i : Nat) :=
  Sha256Frame.blockWords 0 Sha256Frame.bigWord xs.toArray i

private def consume (s : Words) (xs : Bytes) : Words :=
  ((List.range (xs.length / 64)).map (block xs)).foldl step s

private def tail (xs : Bytes) := xs.drop (64 * (xs.length / 64))

def stateOf (xs : Bytes) : State :=
  ⟨consume Sha256Frame.initial xs, xs.length, tail xs⟩

def extend (s : State) (xs : Bytes) : State :=
  let buf := s.pending ++ xs
  ⟨consume s.words buf, s.count + xs.length, tail buf⟩

def digest (s : State) : Bytes :=
  Sha256Frame.digestBytes (consume s.words (s.pending ++ Sha256Frame.suffix s.count))

/-- Include dispatch, copying and every invocation of the block function.
The price depends only on lengths and can be debited before compression. -/
def update (s : State) (xs : Bytes) : Option (State × Nat) := do
  guard (valid s ∧ xs.length ≤ 520 ∧ s.count + xs.length < 2^61)
  let n := s.pending.length + xs.length
  let ticks := 1 + VM.units (40 + n) + n / 64 + VM.units (40 + n % 64)
  return (extend s xs, ticks)

def finish (s : State) : Option (Bytes × Nat) := do
  guard (valid s)
  let n := s.pending.length
  return (digest s, 1 + VM.units (40 + n) + (n + 9 + 63) / 64 + VM.units 32)

theorem encoded_size (s : State) (ok : valid s) :
    (encode s).length = 40 + s.count % 64 ∧ (encode s).length ≤ 103 := by
  simp [encode, Sha256Frame.digestBytes, Host.le, ok.2]
  omega

private def unpack (raw : Bytes) : State :=
  let word := fun i => (VM.littleEndian ((raw.drop i).take 4).reverse).toUInt32
  ⟨⟨word 0, word 4, word 8, word 12, word 16, word 20, word 24, word 28⟩,
   VM.littleEndian ((raw.drop 32).take 8), raw.drop 40⟩

def decode (raw : Bytes) : Option State := do
  guard (40 ≤ raw.length ∧ raw.length ≤ 103)
  let s := unpack raw
  guard (valid s)
  return s

private theorem little_le (width n : Nat) (fits : n < 256^width) :
    VM.littleEndian (Host.le width n) = n := by
  induction width generalizing n with
  | zero =>
    have : n = 0 := by simpa using fits
    subst n
    rfl
  | succ width ih =>
    have split : Host.le (width+1) n = UInt8.ofNat n :: Host.le width (n / 256) := by
      simp only [Host.le, List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_succ]
      simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm]
    rw [split]
    change (UInt8.ofNat n).toNat + 256 * VM.littleEndian (Host.le width (n/256)) = n
    rw [Nat.pow_succ] at fits
    rw [ih _ (by omega)]
    change n % 256 + 256 * (n / 256) = n
    omega

theorem decode_encode (s : State) (ok : valid s) : decode (encode s) = some s := by
  have word (w : UInt32) : (VM.littleEndian (Host.le 4 w.toNat)).toUInt32 = w := by
    rw [little_le _ _ w.toNat_lt]
    simp
  have count : VM.littleEndian (Host.le 8 s.count) = s.count :=
    little_le _ _ (by have := ok.1; omega)
  have full : unpack (encode s) = s := by
    change State.mk (s.words.map fun w => (VM.littleEndian (Host.le 4 w.toNat)).toUInt32)
      (VM.littleEndian (Host.le 8 s.count)) s.pending = s
    simp only [Sha256Core.State.map, word, count]
  obtain ⟨width, cap⟩ := encoded_size s ok
  have minimum : 40 ≤ (encode s).length := by omega
  simp [decode, guard, full, ok, minimum, cap]

private theorem first_blocks (xs ys : Bytes) (i : Nat) (h : i < xs.length / 64) :
    block (xs ++ ys) i = block xs i := by
  apply Vector.ext
  intro j hj
  simp only [block, Sha256Frame.blockWords, Vector.getElem_ofFn, List.getElem?_toArray]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

private theorem more_blocks (xs ys : Bytes) (i : Nat) :
    block (xs ++ ys) (xs.length / 64 + i) = block (tail xs ++ ys) i := by
  rw [tail, ← List.drop_append_of_le_length (by omega)]
  apply Vector.ext
  intro j hj
  simp only [block, Sha256Frame.blockWords, Vector.getElem_ofFn, List.getElem?_toArray,
    List.getElem?_drop, Nat.mul_add, Nat.add_assoc]

private theorem consume_append (s : Words) (xs ys : Bytes) :
    consume s (xs ++ ys) = consume (consume s xs) (tail xs ++ ys) := by
  have counts : (xs ++ ys).length / 64 = xs.length / 64 + (tail xs ++ ys).length / 64 := by
    simp only [tail, List.length_append, List.length_drop]
    omega
  have first : (List.range (xs.length / 64)).map (block (xs ++ ys)) =
      (List.range (xs.length / 64)).map (block xs) :=
    List.map_congr_left fun i hi => first_blocks xs ys i (List.mem_range.mp hi)
  unfold consume
  rw [counts, List.range_add, List.map_append, first, List.foldl_append, List.map_map]
  simp only [Function.comp_def, more_blocks]

/-- Every split position gives the same words, length and pending
bytes, including a split in the middle of a word or block. -/
theorem extend_eq (xs ys : Bytes) : extend (stateOf xs) ys = stateOf (xs ++ ys) := by
  simp only [extend, stateOf, List.length_append]
  rw [consume_append Sha256Frame.initial xs ys]
  unfold tail
  rw [← List.drop_append_of_le_length (by omega), List.drop_drop]
  congr 2
  simp only [List.length_drop, List.length_append]
  omega

theorem digest_eq (xs : Bytes) : digest (stateOf xs) = Hash.sha256 xs := by
  change _ = Hash.sha256WithBlock step xs
  rw [Hash.sha256WithBlock_as_plan]
  simp only [digest, stateOf]
  rw [← consume_append]
  simp only [consume, List.foldl_map, block,
    Sha256Frame.process, id_eq, List.map_id, List.size_toArray]

theorem stateOf_valid (xs : Bytes) (size : xs.length < 2^61) : valid (stateOf xs) := by
  simp only [valid, stateOf, tail, List.length_drop]
  omega

theorem update_eq (xs ys : Bytes) (chunk : ys.length ≤ 520)
    (size : xs.length + ys.length < 2^61) :
    (update (stateOf xs) ys).map Prod.fst = some (stateOf (xs ++ ys)) := by
  have ok := stateOf_valid xs (by omega)
  have bound : (stateOf xs).count + ys.length < 2^61 := size
  simp [update, guard, ok, chunk, bound, extend_eq]

theorem finish_eq (xs : Bytes) (size : xs.length < 2^61) :
    (finish (stateOf xs)).map Prod.fst = some (Hash.sha256 xs) := by
  simp [finish, guard, stateOf_valid xs size, digest_eq]

theorem update_valid (s : State) (xs : Bytes) (ok : valid s)
    (size : s.count + xs.length < 2^61) : valid (extend s xs) := by
  have pending := ok.2
  simp only [valid, extend, tail, List.length_drop, List.length_append]
  omega

/-- Finalization charges the exact number of blocks, including the
second padding block when there are at least 56 pending bytes. -/
theorem final_blocks (s : State) (ok : valid s) :
    (s.pending ++ Sha256Frame.suffix s.count).length =
      64 * ((s.pending.length + 9 + 63) / 64) := by
  simp [Sha256Frame.suffix, ok.2]
  omega

def start : Bytes × Nat := (encode initial, 1 + VM.units 40)

theorem start_eq : start = (encode (stateOf []), 6) := by rfl

def updateBytes (raw xs : Bytes) : Option (Bytes × Nat) := do
  let s ← decode raw
  let (next, ticks) ← update s xs
  return (encode next, ticks)

def finishBytes (raw : Bytes) : Option (Bytes × Nat) := do
  let s ← decode raw
  finish s

theorem continue_encoded (xs ys : Bytes) (chunk : ys.length ≤ 520)
    (size : xs.length + ys.length < 2^61) :
    (updateBytes (encode (stateOf xs)) ys).map Prod.fst =
      some (encode (stateOf (xs ++ ys))) := by
  have ok := stateOf_valid xs (by omega)
  have bound : (stateOf xs).count + ys.length < 2^61 := size
  simp [updateBytes, decode_encode _ ok, update, guard, ok, chunk, bound, extend_eq]

theorem finish_encoded (xs : Bytes) (size : xs.length < 2^61) :
    (finishBytes (encode (stateOf xs))).map Prod.fst = some (Hash.sha256 xs) := by
  simp only [finishBytes, decode_encode _ (stateOf_valid xs size), Option.bind_eq_bind, Option.bind_some]
  exact finish_eq xs size

private def run (chunks : List Bytes) : Option (Bytes × Nat) := do
  let mut s := start.1
  let mut total := start.2
  for chunk in chunks do
    let (next, work) ← updateBytes s chunk
    s := next
    total := total + work
  let (out, ticks) ← finishBytes s
  return (out, total + ticks)

#guard run [] == some
  (VM.bigEndian 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 32, 17)
#guard run [List.replicate 55 0] == some
  (VM.bigEndian 0x02779466cdec163811d078815c633f21901413081449002f24aa3e80f0b88ef7 32, 49)
#guard run [List.replicate 56 0] == some
  (VM.bigEndian 0xd4817aa5497628e7c77e6b606107042bbba3130888c5f47a375e6179be789fbb 32, 50)
#guard run [List.replicate 520 0, List.replicate 505 0] == some
  (VM.bigEndian 0xc55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48 32, 188)
#guard run [List.replicate 521 0] == none
#guard finishBytes (start.1.take 39) == none
#guard finishBytes (start.1 ++ [0]) == none
#guard finishBytes (encode {initial with count := 2^61}) == none
#guard updateBytes (encode ⟨initial.words, 2^61 - 1, List.replicate 63 0⟩) [1] == none

end RegScript.Extensions.StreamingSha
