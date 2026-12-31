import RegScript.Nano.Symbolic.Compact
import RegScript.Nano.Symbolic.ActiveChain

namespace RegScript.NanoBase.Symbolic.Frame.Midstate
open Std.Tactic.BVDecide ShaMessage Extensions

abbrev Words := Sha256Core.State ShaBlock.Word

/-- The compression state and the full byte count may come from witness
wires. The pending length is fixed by the decoded register shape. -/
structure State where
  words : Words
  count : BVExpr 64
  pending : Value

def view (env : BVExpr.Assignment) (s : State) : StreamingSha.State :=
  ⟨s.words.map (ShaBlock.value env), (s.count.eval env).toNat, readValue env s.pending⟩

def initial : State := ⟨Sha256Frame.initial.map ShaBlock.ops.literal, .const 0, []⟩

theorem initial_eq (env : BVExpr.Assignment) : view env initial = StreamingSha.initial := rfl

private def word (raw : Value) (i : Nat) : ShaBlock.Word :=
  .extract 0 32 (little ((raw.drop i).take 4).reverse)

private theorem word_eq (env : BVExpr.Assignment) (raw : Value) (i : Nat) :
    ShaBlock.value env (word raw i) =
      (VM.littleEndian (((readValue env raw).drop i).take 4).reverse).toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp only [word, ShaBlock.value, UInt32.toNat_ofBitVec, BVExpr.eval_extract,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, little_eq env ((raw.drop i).take 4).reverse
      (by simp only [List.length_reverse, List.length_take]; omega),
    readValue, List.map_reverse, List.map_take, List.map_drop]
  rfl

def unpack (raw : Value) : State :=
  ⟨⟨word raw 0, word raw 4, word raw 8, word raw 12, word raw 16, word raw 20,
    word raw 24, word raw 28⟩, little ((raw.drop 32).take 8), raw.drop 40⟩

theorem unpack_eq (env : BVExpr.Assignment) (raw : Value) :
    view env (unpack raw) = StreamingSha.unpack (readValue env raw) := by
  simp only [view, unpack, Sha256Core.State.map, word_eq, StreamingSha.unpack,
    little_eq env ((raw.drop 32).take 8) (by rw [List.length_take]; omega), readValue, List.map_take, List.map_drop]

def fits (s : State) (n : Nat) : Predicate :=
  .literal (.bin s.count .ult (.const (BitVec.ofNat 64 (2^61 - n))))

theorem fits_eq (env : BVExpr.Assignment) (s : State) (n : Nat) :
    (fits s n).eval env = true ↔ (view env s).count + n < 2^61 := by
  change (s.count.eval env).ult (BitVec.ofNat 64 (2^61 - n)) = true ↔
    (s.count.eval env).toNat + n < 2^61
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^61 - n < 2^64 by omega)]
  omega

def valid (s : State) : Predicate :=
  both (fits s 0) (.literal (.bin (.extract 0 6 s.count) .eq
    (.const (BitVec.ofNat 6 s.pending.length))))

theorem valid_eq (env : BVExpr.Assignment) (s : State) (limit : s.pending.length < 64) :
    (valid s).eval env = true ↔ StreamingSha.valid (view env s) := by
  simp only [valid, both, BVLogicalExpr.eval_gate, Gate.eval, Bool.and_eq_true, fits_eq, Nat.add_zero,
    BVLogicalExpr.eval_literal, BVPred.eval, BVBinPred.eval, beq_iff_eq, BVExpr.eval_extract, BVExpr.eval_const,
    ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt limit, StreamingSha.valid, view, readValue, List.length_map]
  exact and_congr_right fun _ => eq_comm

private def step (s : Words) (w : Vector ShaBlock.Word 16) :=
  Sha256Core.block ShaBlock.ops s w.toArray

private def block (xs : Value) (i : Nat) :=
  Sha256Frame.blockWords (literal 0) ShaMessage.join xs.toArray i

private theorem block_eq (env : BVExpr.Assignment) (xs : Value) (i : Nat) :
    (block xs i).map (ShaBlock.value env) = StreamingSha.block (readValue env xs) i := by
  have field (j : Nat) : byte env (xs.toArray[j]?.getD (literal 0)) =
      ((xs.toArray.map (byte env))[j]?).getD 0 := by
    rw [Array.getElem?_map]
    cases xs.toArray[j]? <;> rfl
  apply Vector.ext
  intro j hj
  simp only [block, StreamingSha.block, Sha256Frame.blockWords, Vector.getElem_map,
    Vector.getElem_ofFn, ShaMessage.join_eq, field, readValue]
  simp

private def consume (s : Words) (xs : Value) : Words :=
  ((List.range (xs.length / 64)).map (block xs)).foldl step s

private theorem consume_eq (env : BVExpr.Assignment) (s : Words) (xs : Value) :
    (consume s xs).map (ShaBlock.value env) =
      StreamingSha.consume (s.map (ShaBlock.value env)) (readValue env xs) := by
  simp only [consume, StreamingSha.consume, readValue, List.length_map]
  generalize List.range (xs.length / 64) = blocks
  induction blocks generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, ih]
    have h := (ShaBlock.preserves env).block_eq s (block xs i).toArray
    rw [← Vector.toArray_map, block_eq] at h
    rw [step, h]
    rfl

private def digestBytes (s : Words) : Value :=
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap (encode 4)

private theorem digestBytes_eq (env : BVExpr.Assignment) (s : Words) :
    readValue env (digestBytes s) = Sha256Frame.digestBytes (s.map (ShaBlock.value env)) := by
  simp only [readValue, digestBytes, encode, Sha256Frame.digestBytes, Sha256Core.State.map,
    List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_reverse, List.map_map]
  rfl

private def extend (s : State) (xs : Value) : State :=
  let buf := s.pending ++ xs
  ⟨consume s.words buf, .bin s.count .add (.const (BitVec.ofNat 64 xs.length)),
    buf.drop (64 * (buf.length / 64))⟩

private theorem extend_eq (env : BVExpr.Assignment) (s : State) (xs : Value)
    (size : (view env s).count + xs.length < 2^61) :
    view env (extend s xs) = StreamingSha.extend (view env s) (readValue env xs) := by
  change (s.count.eval env).toNat + xs.length < 2^61 at size
  simp only [view, extend, consume_eq, StreamingSha.extend, StreamingSha.tail, readValue,
    List.map_append, List.map_drop, List.length_append, List.length_map,
    BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2^64),
    Nat.mod_eq_of_lt (by omega : (s.count.eval env).toNat + xs.length < 2^64)]

/-- The validated count gives the full bit length. Its residue is the
public pending length, so padding requires no symbolic indexing. -/
private def suffix (s : State) : Value :=
  let bits : BVExpr 64 := .append (.extract 0 61 s.count) (.const 0#3) rfl
  literal 0x80 :: (List.replicate ((119 - s.pending.length) % 64) (literal 0) ++ encode 8 bits)

private theorem suffix_eq (env : BVExpr.Assignment) (s : State)
    (h : StreamingSha.valid (view env s)) :
    readValue env (suffix s) = Sha256Frame.suffix (view env s).count := by
  have short : (s.count.eval env).toNat < 2^61 := h.1
  have pending : s.pending.length = (s.count.eval env).toNat % 64 := by
    simpa only [view, readValue, List.length_map] using h.2
  simp only [readValue, suffix, Sha256Frame.suffix, view, pending, List.map_cons, List.map_append,
    List.map_replicate, encode_eq, BVExpr.eval_append, BVExpr.eval_extract, BVExpr.eval_const,
    BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt short,
    BitVec.toNat_zero, Nat.or_zero, Nat.shiftLeft_eq, VM.bigEndian, List.map_reverse]
  rw [Nat.mul_comm _ (2^3)]
  rfl

private def exportState (s : State) : Value :=
  digestBytes s.words ++ (encode 8 s.count).reverse ++ s.pending

private theorem exportState_eq (env : BVExpr.Assignment) (s : State) :
    readValue env (exportState s) = StreamingSha.encode (view env s) := by
  have words := digestBytes_eq env s.words
  unfold readValue at words
  simp only [exportState, StreamingSha.encode, view, readValue, List.map_append, words,
    List.map_reverse, encode_eq, VM.bigEndian, List.reverse_reverse, Host.le]

private def finalize (s : State) : Value :=
  digestBytes (consume s.words (s.pending ++ suffix s))

private theorem finalize_eq (env : BVExpr.Assignment) (s : State)
    (h : StreamingSha.valid (view env s)) :
    readValue env (finalize s) = StreamingSha.digest (view env s) := by
  rw [finalize, digestBytes_eq, consume_eq]
  have bytes := suffix_eq env s h
  unfold readValue at *
  rw [List.map_append, bytes]
  rfl

def result (mode : StreamingSha.Mode) (s : State) (parts : List Value) : Value :=
  let next := extend s parts.flatten
  match mode with
  | .update => exportState next
  | .finalize => finalize next

theorem result_eq (env : BVExpr.Assignment) (mode : StreamingSha.Mode) (s : State)
    (parts : List Value) (h : StreamingSha.valid (view env s))
    (size : (view env s).count + parts.flatten.length < 2^61) :
    readValue env (result mode s parts) =
      StreamingSha.result mode (view env s) (parts.map (readValue env)) := by
  have bytes : (parts.map (readValue env)).flatten = readValue env parts.flatten := by
    simp only [readValue, List.map_flatten]
    rfl
  have next := extend_eq env s parts.flatten size
  cases mode with
  | update => simp only [result, StreamingSha.result, bytes, exportState_eq, next]
  | finalize =>
    have ok : StreamingSha.valid (view env (extend s parts.flatten)) := by
      rw [next]
      exact StreamingSha.update_valid _ _ h (by simpa only [readValue, List.length_map] using size)
    simp only [result, StreamingSha.result, bytes, finalize_eq env _ ok, next]

end RegScript.NanoBase.Symbolic.Frame.Midstate
