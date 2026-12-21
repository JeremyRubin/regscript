import RegScript.CSource.Policy.Boundary
import RegScript.CSource.Policy.WordBytes
import RegScript.CSourcePolicyExecWord
import RegScript.CSourcePolicyExecNumber

namespace RegScript.CSource.ReleasePacking
open VM ReleaseWords

/-- Number of iterations of the unsigned packing loop, one per right shift. -/
def byteCount (x : UInt64) : Nat :=
  if x = 0 then 0 else 1 + byteCount (x >>> 8)
termination_by x.toNat
decreasing_by
  have nz : x.toNat ≠ 0 := fun h => by apply ‹x ≠ 0›; exact UInt64.toNat.inj h
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem byteCount_eq (x : UInt64) : byteCount x = (magnitudeLE x.toNat).length := by
  rw [byteCount.eq_def, magnitudeLE.eq_def]
  by_cases h : x = 0
  · simp [h]
  · have nz : x.toNat ≠ 0 := fun hn => h (UInt64.toNat.inj hn)
    have shift : (x >>> (8 : UInt64)).toNat = x.toNat / 256 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp [h, nz, byteCount_eq (x >>> 8), shift, Nat.add_comm]
termination_by x.toNat
decreasing_by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem magnitude_value (n : Nat) : unsigned (magnitudeLE n).reverse = n := by
  rw [magnitudeLE.eq_def]
  split
  · subst n; rfl
  · simp only [List.reverse_cons, unsigned_append, magnitude_value (n/256)]
    simp [unsigned, Nat.toUInt8]
    change n / 256 * 256 + n % 256 = n
    omega
termination_by n
decreasing_by omega

theorem magnitude_size (fuel n : Nat) (bound : n < 256^fuel) : (magnitudeLE n).length ≤ fuel := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simp at bound; omega
    simp [this, magnitudeLE.eq_def]
  | succ k ih =>
    rw [magnitudeLE.eq_def]
    split
    · simp
    · have := ih (n/256) (by rw [Nat.pow_succ] at bound; omega)
      simp; omega

theorem chunks_size (k : Nat) (m : UInt64) (neg : Bool) (bound : m.toNat < 256^k) :
    (CPolicyEncode.chunks m neg).length ≤ k + 1 := by
  rw [← CPolicyEncode.chunks_eq]
  generalize hm : m.toNat = n at *
  clear hm m
  induction k generalizing n with
  | zero =>
    have h : n = 0 := by simp at bound; omega
    simp [h, PolicyNumber.encodeMagnitude.eq_def]
  | succ k ih =>
    rw [PolicyNumber.encodeMagnitude.eq_def]
    have lower := ih (n/256) (by rw [Nat.pow_succ] at bound; omega)
    cases neg <;> simp <;> split <;> simp_all <;> split <;> simp_all <;> omega

theorem signed_size (x : UInt64) : (CPolicyEncode.encodeBits x).length ≤ 9 := by
  unfold CPolicyEncode.encodeBits
  split
  · simp
  · exact chunks_size 8 _ _ (CPolicyEncode.magnitude x).toNat_lt

theorem minimal_write (little : Bool) (x : UInt64) :
    WordBytes.write (byteCount x) little x =
    if little then magnitudeLE x.toNat else (magnitudeLE x.toNat).reverse := by
  have bytes := bigEndian_unsigned (magnitudeLE x.toNat).reverse
  rw [magnitude_value, List.length_reverse] at bytes
  rw [WordBytes.write_eq, byteCount_eq, bytes]
  cases little <;> simp

/-- The C unsigned case first counts the bytes, then writes to a buffer of
that width. For signed bytes the C routine supplies the actual byte count. -/
def packValue (format : UInt8) (x : UInt64) : Option Bytes :=
  if format > WordBoundary.layout.lastFormat.toUInt8 then none
  else if format = 0 then PolicyExec.Word.encode x
  else some (WordBytes.write (byteCount x) (format == 1) x)

def unpackValue (format : UInt8) (bs : Bytes) : Option UInt64 := do
  guard (format ≤ WordBoundary.layout.lastFormat.toUInt8)
  if format = 0 then
    let x ← PolicyExec.Number.decode bs
    let canonical ← PolicyExec.Word.encode x
    guard (canonical.length = bs.length ∧ (canonical.isEmpty ∨ canonical = bs))
    return x
  else
    guard (bs.length ≤ 8)
    return WordBytes.read bs (format == 1)

private theorem otherFormat (f : UInt8) (a : f ≠ 0) (b : f ≠ 1) (c : f ≠ 2) : 2 < f := by
  have table : ∀ i : Fin 256, i.val.toUInt8 ≠ 0 → i.val.toUInt8 ≠ 1 → i.val.toUInt8 ≠ 2 → 2 < i.val.toUInt8 := by decide +kernel
  have check := table ⟨f.toNat,f.toNat_lt⟩
  simp at check
  exact check a b c

theorem packValue_eq (format : UInt8) (x : UInt64) : packValue format x = pack format x := by
  by_cases h0 : format = 0
  · subst format; simp [packValue, WordBoundary.format_limit, pack, PolicyExec.Word.encode_eq]
  by_cases h1 : format = 1
  · subst format; simp [packValue, WordBoundary.format_limit, pack, minimal_write]
  by_cases h2 : format = 2
  · subst format; simp [packValue, WordBoundary.format_limit, pack, minimal_write]
  have gt := otherFormat format h0 h1 h2
  simp [packValue, WordBoundary.format_limit, pack, gt]

theorem unpackValue_eq (format : UInt8) (bs : Bytes) : unpackValue format bs = unpack format bs := by
  have canon (cs : Bytes) : (cs.length = bs.length ∧ (cs = [] ∨ cs = bs)) ↔ bs = cs := by
    cases cs <;> cases bs <;> simp_all [eq_comm]
  by_cases h0 : format = 0
  · subst format; simp [unpackValue, WordBoundary.format_limit, unpack, PolicyExec.Number.decode_eq, PolicyExec.Word.encode_eq, canon, guard]
  by_cases h1 : format = 1
  · subst format; simp [unpackValue, WordBoundary.format_limit, unpack, WordBytes.read_eq, guard]
  by_cases h2 : format = 2
  · subst format; simp [unpackValue, WordBoundary.format_limit, unpack, WordBytes.read_eq, guard]
  have gt := otherFormat format h0 h1 h2
  simp [unpackValue, WordBoundary.format_limit, unpack, UInt8.not_le.mpr gt, guard, failure, Option.bind]

theorem unpack_size {f : UInt8} {bs : Bytes} {x : UInt64} (ok : unpackValue f bs = some x) :
    bs.length ≤ 9 := by
  by_cases small : bs.length ≤ 9
  · exact small
  have big : ¬bs.length ≤ 8 := by omega
  by_cases signed : f = 0 <;> simp [unpackValue, signed, PolicyExec.Number.decode_eq,
    CPolicyWord.decodeBits, show ¬bs.length ≤ 9 by omega, big, guard] at ok
  split at ok <;> simp_all [failure, Option.bind]

theorem pack_size {f : UInt8} {x : UInt64} {bs : Bytes} (ok : packValue f x = some bs) :
    bs.length ≤ 9 := by
  unfold packValue at ok
  split at ok
  · contradiction
  · split at ok
    · rw [PolicyExec.Word.encode_eq, Option.some.injEq] at ok
      subst bs; exact signed_size x
    · rw [minimal_write, Option.some.injEq] at ok
      subst bs
      have := magnitude_size 8 x.toNat x.toNat_lt
      split <;> simp_all <;> omega

theorem cost (n : Nat) (bound : n ≤ 9) :
    1 + (if n > 8 then 1 else 0) = units (max 8 n) := by
  simp only [units]; split <;> omega

end RegScript.CSource.ReleasePacking
