import Std.Tactic.BVDecide
import RegScript.Nano.Hashing.ShaDigest
import RegScript.Sha256Frame

namespace RegScript.NanoBase.ShaMessage
open Std.Tactic.BVDecide

abbrev ByteExpr := BVExpr 8
def literal (c : UInt8) : ByteExpr := .const c.toBitVec
def join (a b c d : ByteExpr) : ShaBlock.Word :=
  match a, b, c, d with
  | .const p, .const q, .const r, .const t => .const (p ++ (q ++ (r ++ t)))
  | _, _, _, _ => .append a (.append b (.append c d rfl) rfl) rfl

def symbolic (n : Nat) := List.ofFn fun i : Fin n => (BVExpr.var i.val : ByteExpr)
def assignment (input : Vector UInt8 n) : BVExpr.Assignment :=
  Lean.RArray.ofFn (fun i : Fin (n+1) =>
    BVExpr.PackedBitVec.mk ((input.toArray[i.val]?).getD 0).toBitVec) (by omega)

def byte (a : BVExpr.Assignment) (x : ByteExpr) : UInt8 := ⟨x.eval a⟩

theorem bytes_eq (input : Vector UInt8 n) :
    (symbolic n).map (byte (assignment input)) = input.toList := by
  apply List.ext_getElem
  · simp [symbolic]
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₂
    simp only [symbolic, List.getElem_map, List.getElem_ofFn, byte, BVExpr.eval_var,
      assignment, BVExpr.Assignment.get]
    rw [Lean.RArray.get_ofFn _ _ (⟨i,by omega⟩ : Fin (n+1))]
    simp [hi]

private theorem bigWord_bits (a b c d : UInt8) :
    (a.toBitVec ++ (b.toBitVec ++ (c.toBitVec ++ d.toBitVec))) =
      (Sha256Frame.bigWord a b c d).toBitVec := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_append, UInt8.toNat_toBitVec, UInt32.toNat_toBitVec,
    Sha256Frame.bigWord, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, Nat.or_assoc]
  have fit (x : UInt8) (n : Nat) (h : n ≤ 24) :
      (x.toNat <<< n) % 2^32 = x.toNat <<< n := by
    rw [Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    change _ < 2^8 * 2^24
    exact Nat.mul_lt_mul_of_lt_of_le x.toNat_lt
      (Nat.pow_le_pow_right (by decide) h) (by omega)
  change _ = ((a.toNat <<< 24) % 2^32 ||| ((b.toNat <<< 16) % 2^32 |||
    ((c.toNat <<< 8) % 2^32 ||| d.toNat)))
  rw [fit a 24 (by decide), fit b 16 (by decide), fit c 8 (by decide)]

theorem join_eq (a : BVExpr.Assignment) (p q r t : ByteExpr) :
    ShaBlock.value a (join p q r t) = Sha256Frame.bigWord (byte a p) (byte a q) (byte a r) (byte a t) := by
  apply UInt32.toBitVec_inj.mp
  rw [← bigWord_bits]
  unfold join
  split <;> rfl

private def step (st : Sha256Core.State ShaBlock.Word) (w : Vector ShaBlock.Word 16) :=
  Sha256Core.block ShaBlock.ops st w.toArray

private def symbolicState (bs : List ByteExpr) :=
  Sha256Frame.process literal join step (Sha256Frame.initial.map ShaBlock.ops.literal) bs

private def referenceState (bs : Bytes) :=
  Sha256Frame.process id Sha256Frame.bigWord
    (fun st w => Sha256Core.block (Hash.blockWords Hash.nativeWords) st w.toArray) Sha256Frame.initial bs

private theorem state_eq (bs : List ByteExpr) (a : BVExpr.Assignment) :
    (symbolicState bs).map (ShaBlock.value a) = referenceState (bs.map (byte a)) :=
  Sha256Frame.process_map (byte a) (ShaBlock.value a) (Sha256Core.State.map (ShaBlock.value a))
    literal id join Sha256Frame.bigWord step
    (fun st w => Sha256Core.block (Hash.blockWords Hash.nativeWords) st w.toArray)
    (Sha256Frame.initial.map ShaBlock.ops.literal) bs
    (fun _ => rfl) (join_eq a) (fun s ws => (ShaBlock.preserves a).block_eq s ws.toArray)

def hashExpr (bs : List ByteExpr) := ShaBlock.join (symbolicState bs)

private def expression (n : Nat) := hashExpr (symbolic n)

private theorem expression_eq (input : Vector UInt8 n) :
    (expression n).eval (assignment input) = ShaBlock.encoding (referenceState input.toList) := by
  rw [expression, hashExpr, ShaBlock.join_eq, state_eq, bytes_eq]

/-- Symbolic digest bytes can feed subsequent hashes, comparisons, and
other bit-vector circuits without decoding a frame on the host. -/
def digestExpr (bs : List ByteExpr) : List ByteExpr :=
  let s := symbolicState bs
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap fun w =>
    ((List.range 4).map fun i => BVExpr.extract (8*i) 8 w).reverse

theorem digestExpr_length (bs : List ByteExpr) : (digestExpr bs).length = 32 := by
  simp [digestExpr, List.flatMap_cons]

theorem digestExpr_eq (bs : List ByteExpr) (a : BVExpr.Assignment) :
    (digestExpr bs).map (byte a) = Hash.sha256 (bs.map (byte a)) := by
  rw [Hash.sha256, Hash.sha256With, Hash.sha256WithBlock_as_plan]
  change _ = Sha256Frame.digestBytes (referenceState _)
  rw [← state_eq bs a]
  simp only [digestExpr, Sha256Frame.digestBytes, Sha256Core.State.map, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_reverse, List.map_map]
  rfl

/-- A single closed body per public message length. Only its input pins
vary between messages. Padding, state, and every block and round are
compiled into its gates. -/
def circuit (length : Nat) := Circuit.wordProgram (expression length)

def inputFrame (input : Vector UInt8 n) := (circuit n).input (assignment input)

def decode (bits : BitVec 256) := Sha256Frame.digestBytes (ShaBlock.unpack bits)

theorem hashExpr_eq (bs : List ByteExpr) (a : BVExpr.Assignment) :
    decode ((hashExpr bs).eval a) = Hash.sha256 (bs.map (byte a)) := by
  rw [hashExpr, ShaBlock.join_eq, state_eq, decode, ShaBlock.unpack_encoding]
  exact (Hash.sha256WithBlock_as_plan _ _).symm

/-- The 32 output bytes of one physical run equal the release SHA-256
on all raw messages of the specified length, including the empty input. -/
theorem circuit_eq (input : Vector UInt8 n) :
    (run (circuit n).body (inputFrame input)).map (fun f => decode ((circuit n).read f)) =
      some (Hash.sha256 input.toList) := by
  have h := Circuit.wordProgram_eq (expression n) (assignment input)
  change (run (circuit n).body (inputFrame input)).map (circuit n).read = _ at h
  rw [expression_eq] at h
  rw [← Function.comp_def (f := decode), ← Option.map_map, h]
  simp only [Option.map_some, decode, ShaBlock.unpack_encoding]
  exact congrArg some (Hash.sha256WithBlock_as_plan _ _).symm

def compute (input : Vector UInt8 n) := decode ((circuit n).compute (assignment input))

theorem compute_eq (input : Vector UInt8 n) : compute input = Hash.sha256 input.toList := by
  unfold compute circuit
  rw [Circuit.compute_eq, expression_eq, decode, ShaBlock.unpack_encoding]
  exact (Hash.sha256WithBlock_as_plan _ _).symm

end RegScript.NanoBase.ShaMessage
