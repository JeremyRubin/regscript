import RegScript.Base
import RegScript.Hash
import RegScript.ReleasePolicy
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

inductive Mode where
  | update
  | finalize

/-- Only the pending prefix and this vector need compression. -/
def blocks (mode : Mode) (n : Nat) : Nat :=
  match mode with
  | .update => n / 64
  | .finalize => VM.blocks n

/-- The charge computed from segment lengths covers exactly the blocks
absorbed by the update and the suffix padded with the full byte count. -/
theorem finalize_blocks (s : State) (parts : List Bytes) (ok : valid s)
    (size : s.count + parts.flatten.length < 2^61) :
    let next := extend s parts.flatten
    blocks .finalize (s.pending.length + (parts.map List.length).sum) =
      (s.pending ++ parts.flatten).length / 64 +
      (next.pending ++ Sha256Frame.suffix next.count).length / 64 := by
  dsimp only
  rw [final_blocks _ (update_valid s _ ok size), List.length_append, ← List.length_flatten]
  simp only [blocks, VM.blocks, extend, tail, List.length_drop, List.length_append]
  omega

def result (mode : Mode) (s : State) (parts : List Bytes) : Bytes :=
  let next := extend s parts.flatten
  match mode with
  | .update => encode next
  | .finalize => digest next

/-- The control layer charges dispatch. Read the state before any
group pop can consume the slot containing it. -/
def stream (dst : Nat) (ord : Option Nat) : ReleaseMachine.Op Unit := do
  let flag ← ReleaseMachine.codeByte
  let mode := if flag < 128 then Mode.update else Mode.finalize
  let raw ← ReleaseMachine.source ord (flag &&& 0x7f)
  let s ← liftM (decode raw)
  let parts ← ReleaseMachine.segments ord
  let len := (parts.map List.length).sum
  guard (parts.all (fun part => part.length ≤ 520) ∧ s.count + len < 2^61)
  let work := blocks mode (s.pending.length + len)
  ReleaseMachine.debit (VM.units parts.length + work)
  ReleaseMachine.hashCount 1 work
  ReleaseMachine.write dst (result mode s parts)

theorem continue_encoded (xs : Bytes) (parts : List Bytes)
    (size : xs.length + parts.flatten.length < 2^61) :
    decode (result .update (stateOf xs) parts) = some (stateOf (xs ++ parts.flatten)) := by
  simp only [result, extend_eq]
  exact decode_encode _ (stateOf_valid _ (by simpa using size))

theorem finish_encoded (xs : Bytes) (parts : List Bytes) :
    result .finalize (stateOf xs) parts = Hash.sha256 (xs ++ parts.flatten) := by
  simp only [result, extend_eq, digest_eq]

/-- A precomputed tag state includes the full first block in the count. -/
def taggedState (tag : String) : State :=
  let h := Hash.sha256 tag.toUTF8.data.toList
  stateOf (h ++ h)

theorem tagged_eq (tag : String) (parts : List Bytes) :
    result .finalize (taggedState tag) parts = Host.tagged Hash.sha256 tag parts.flatten := by
  unfold taggedState Host.tagged
  exact finish_encoded _ _

theorem tagged_size (tag : String) :
    (taggedState tag).count = 64 ∧ (encode (taggedState tag)).length = 40 := by
  have ok : valid (taggedState tag) := stateOf_valid _ (by simp)
  rw [(encoded_size _ ok).1]
  simp [taggedState, stateOf]

/- Exercise the operand bytes after the header, with r0
holding the initial state and also receiving the result. -/
private def machine (code : Bytes) (ticks : Nat) (xs : Bytes := [])
    (s : State := initial) : ReleaseMachine.State :=
  { code, remaining := ticks, registers := fun r => if r.val = 0 then encode s else xs }

private def run (m : ReleaseMachine.State) : Option (Bytes × Nat) := do
  let (_, out) ← stream 0 none m
  guard out.code.isEmpty
  return (out.registers 0, out.remaining)

#guard run (machine [0x80, 0] 1) == some
  (VM.bigEndian 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 32, 0)
#guard run (machine [0x80, 1, 1] 4 (List.replicate 55 0)) == some
  (VM.bigEndian 0x02779466cdec163811d078815c633f21901413081449002f24aa3e80f0b88ef7 32, 0)
#guard run (machine [0x80, 1, 1] 5 (List.replicate 56 0)) == some
  (VM.bigEndian 0xd4817aa5497628e7c77e6b606107042bbba3130888c5f47a375e6179be789fbb 32, 0)

-- z256, z256, z8 supply 520 bytes. The last 505 come from r1.
private def splitMessage : Option (Bytes × Nat) := do
  let (_, m) ← stream 0 none (machine [0, 3, 0x21, 0x21, 0x28, 0x80, 1, 1] 23
    (List.replicate 505 0))
  run m

#guard splitMessage == some
  (VM.bigEndian 0xc55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48 32, 0)

private def branch (ticks : Nat) : ReleaseMachine.State :=
  { machine [0x80, 1, 0x81] ticks [] (taggedState "TapBranch") with
    banks := [⟨⟨32, 2, false⟩, [List.replicate 32 0, List.replicate 32 1]⟩] }

#guard run (branch 5) == some
  (VM.bigEndian 0xf4c726824c00da5b61a25587621008d7a6d46a4d7e9f8f50faf018f066482312 32, 0)
#guard run (branch 4) == none

-- The same tagged hash with two separate register selectors.
private def registerBranch : ReleaseMachine.State :=
  { branch 5 with
    code := [0x80, 2, 2, 3]
    registers := fun r =>
      if r.val = 0 then encode (taggedState "TapBranch")
      else List.replicate 32 (if r.val = 2 then 0 else 1) }

#guard run registerBranch == run (branch 5)

-- One group costs one selector read and two passes over its members.
private def emptyBank (selectors : Bytes) (ticks : Nat) : ReleaseMachine.State :=
  { machine (0 :: selectors.length.toUInt8 :: selectors) ticks with
    banks := [⟨⟨1, 64, true⟩, List.replicate 64 []⟩] }

#guard run (emptyBank [0x88] 5) == some (encode initial, 0)
#guard run (emptyBank [0xbf, 0x20] 100) == none

#guard run (machine [0x80, 4, 0x21, 0x21, 0x21, 0x21] 20) == some
  (VM.bigEndian 0x5f70bf18a086007016e948b04aed3b82103a36bea41755b6cddfaf10ace3c6ef 32, 0)
#guard run (machine [0x80, 5, 0x21, 0x21, 0x21, 0x21, 0x10] 20) == splitMessage

-- All 64 selectors can read a full register, even with a maximal pending tail.
private def fullVector (ticks : Nat) : ReleaseMachine.State :=
  machine (0x80 :: 64 :: List.replicate 64 1) ticks (List.replicate 520 0)
    (stateOf (List.replicate 63 0))

#guard run (fullVector 546) == some
  (VM.bigEndian 0xd56d9049d6a3c9b4fc5d485ddf51b4c83181b33b4e604fb3b90c42ec546dbc02 32, 0)
#guard run (fullVector 545) == none

#guard run (machine [0, 1, 1] 100 (List.replicate 521 0)) == none
#guard run (machine (0 :: 64 :: List.replicate 64 0x20) 24) == some (encode initial, 0)
#guard run (machine (0 :: 65 :: List.replicate 65 0x20) 100) == none
#guard run (machine [0x80, 2, 1] 100) == none
#guard decode ((encode initial).take 39) |>.isNone
#guard decode (encode initial ++ [0]) |>.isNone
#guard decode (encode {initial with count := 2^61}) |>.isNone
#guard run (machine [0x80, 1, 0x11] 100 [] ⟨initial.words, 2^61 - 1, List.replicate 63 0⟩) == none

end RegScript.Extensions.StreamingSha
