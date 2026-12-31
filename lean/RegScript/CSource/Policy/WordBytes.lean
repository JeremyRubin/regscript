import RegScript.CSource.Policy.Unsigned
import RegScript.ReleaseWords

/-! Interpret the two loops in policy.c on a backed immutable input span
and exclusive writable output span. Widths are at most eight in the
instruction handlers. The output proof allows arbitrary initial storage. -/
namespace RegScript.CSource.WordBytes
open VM

open RestrictedC.Verifier.Policy (WordOrder)
open UnsignedWord (reader writer read_layout write_layout)

/-- The loop guard protects both subtractions in n - 1 - i.
The selected address stays inside the same span in either order. -/
theorem address_bounds (order : WordOrder) (little : Bool) {n i : Nat} (active : i < n) :
    1 ≤ n ∧ i ≤ n - 1 ∧ order.address n i little < n := by
  unfold WordOrder.address
  split <;> omega

private def reads (bs : Bytes) (little : Bool) : Bytes :=
  List.ofFn fun i : Fin bs.length =>
    bs[reader.address bs.length i little]'(address_bounds reader little i.isLt).2.2

def read (bs : Bytes) (little : Bool) : UInt64 :=
  (reads bs little).foldl (fun v b => (v <<< reader.shift.toUInt64) ||| b.toUInt64) 0

private theorem reads_eq (bs : Bytes) (little : Bool) :
    reads bs little = if little then bs.reverse else bs := by
  apply List.ext_getElem
  · cases little <;> simp [reads]
  · intro i h _
    cases little <;> simp [reads, read_layout, WordOrder.address, List.getElem_reverse]

private theorem step (a : UInt64) (b : UInt8) :
    (a <<< (8 : UInt64)) ||| b.toUInt64 = a * 256 + b.toUInt64 := by
  have low : b.toNat < 2^8 := b.toNat_lt
  have small : b.toNat < 2^64 := by omega
  have packed := congrArg (fun n => n % 2^64) (Nat.shiftLeft_add_eq_or_of_lt low a.toNat)
  simp only [Nat.or_mod_two_pow,Nat.mod_eq_of_lt small,Nat.shiftLeft_eq] at packed
  apply UInt64.toNat_inj.mp
  simpa [UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_add,UInt64.toNat_mul,
    Nat.shiftLeft_eq,Nat.mod_add_mod] using packed.symm

private theorem fold (bs : Bytes) (a : Nat) :
    bs.foldl (fun v b => (v <<< (8 : UInt64)) ||| b.toUInt64) a.toUInt64 =
    (bs.foldl (fun n b => n * 256 + b.toNat) a).toUInt64 := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [step a.toUInt64 b]
    have h : a.toUInt64 * 256 + b.toUInt64 = (a*256+b.toNat).toUInt64 := by
      apply UInt64.toNat.inj
      simp [UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod, Nat.mul_mod]
    rw [h, ih]

/-- Byte accumulation in uint64 agrees with the unsigned magnitude modulo
2^64, even on longer spans. Numeric operands impose their own widths. -/
theorem read_eq (bs : Bytes) (little : Bool) :
    read bs little = (unsigned (if little then bs.reverse else bs)).toUInt64 := by
  unfold read
  rw [reads_eq, read_layout]
  exact fold _ 0

/-- The arithmetic reader visits the low byte first. Both the memory
access and the shift must be in range at each iteration. -/
def readFixed (bs : Bytes) (width shift : Nat) : Option UInt64 :=
  (List.range width).foldlM (fun (word : UInt64) i => do
    guard (shift * i < 64)
    return word ||| (← bs[i]?).toUInt64 <<< (shift * i).toUInt64) 0

private theorem readOctets (a b c d e f g h : UInt8) :
    readFixed [a,b,c,d,e,f,g,h] 8 8 = some (read [a,b,c,d,e,f,g,h] true) := by
  unfold read
  rw [reads_eq, read_layout]
  change some ((0 : UInt64) ||| a.toUInt64 <<< 0 ||| b.toUInt64 <<< 8 |||
    c.toUInt64 <<< 16 ||| d.toUInt64 <<< 24 ||| e.toUInt64 <<< 32 |||
    f.toUInt64 <<< 40 ||| g.toUInt64 <<< 48 ||| h.toUInt64 <<< 56) = _
  apply congrArg some
  simp only [List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil, ↓reduceIte,
    show (8 : Nat).toUInt64 = 8 from rfl]
  simp only [UInt64.shiftLeft_zero, UInt64.zero_shiftLeft, UInt64.zero_or, UInt64.shiftLeft_or]
  simp (disch := decide) only [← UInt64.shiftLeft_add, UInt64.reduceAdd]
  have mirror (p q r s t u v w : UInt64) :
      p ||| q ||| r ||| s ||| t ||| u ||| v ||| w =
      w ||| v ||| u ||| t ||| s ||| r ||| q ||| p := by ac_rfl
  exact mirror _ _ _ _ _ _ _ _

theorem readFixed_eq (bs : Bytes) (width : bs.length = 8) :
    readFixed bs 8 8 = some (unsigned bs.reverse).toUInt64 := by
  have same : readFixed bs 8 8 = some (read bs true) := by
    let octet (i : Fin 8) := bs[i.val]'(by omega)
    have span : bs = List.ofFn octet := by
      apply List.ext_getElem (by simp [width])
      intro i _ _
      simp only [List.getElem_ofFn, octet]
    rw [span]
    exact readOctets (octet 0) (octet 1) (octet 2) (octet 3) (octet 4) (octet 5) (octet 6) (octet 7)
  simpa [read_eq] using same

def fill (n : Nat) (little : Bool) (w : UInt64) (initial : Nat → UInt8) :
    Nat → (Nat → UInt8) × UInt64
  | 0 => (initial, w)
  | i+1 =>
    let (out, remaining) := fill n little w initial i
    let atIndex := writer.address n i little
    (fun j => if j = atIndex then remaining.toUInt8 else out j,
      remaining >>> writer.shift.toUInt64)

/-- Even an incomplete prefix of the stores leaves every byte after
the destination unchanged. The caller need not initialize the buffer. -/
theorem fill_outside (n : Nat) (little : Bool) (w : UInt64) (initial : Nat → UInt8)
    (k j : Nat) (steps : k ≤ n) (outside : n ≤ j) :
    (fill n little w initial k).1 j = initial j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have inside := (address_bounds writer little (show k < n from steps)).2.2
    have ne : j ≠ writer.address n k little := by omega
    simp only [fill, ne, ↓reduceIte, ih (by omega)]

def write (n : Nat) (little : Bool) (w : UInt64) (initial : Nat → UInt8 := fun _ => 0) : Bytes :=
  List.ofFn fun i : Fin n => (fill n little w initial n).1 i

private theorem remaining (n : Nat) (little : Bool) (w : UInt64) (init : Nat → UInt8) (i : Nat) :
    (fill n little w init i).2.toNat = w.toNat >>> (8*i) := by
  induction i with
  | zero => simp [fill]
  | succ i ih =>
    simp only [fill, UInt64.toNat_shiftRight, ih, write_layout]
    change w.toNat >>> (8*i) >>> 8 = _
    rw [← Nat.shiftRight_add, Nat.mul_succ]

private theorem stored (n : Nat) (little : Bool) (w : UInt64) (init : Nat → UInt8)
    (k i : Nat) (ik : i < k) (kn : k ≤ n) :
    (fill n little w init k).1 (writer.address n i little) = (w.toNat >>> (8*i)).toUInt8 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fill]
    by_cases e : i = k
    · subst i
      simp only [ite_true]
      exact congrArg Nat.toUInt8 (remaining n little w init k)
    · have disjoint : writer.address n i little ≠ writer.address n k little := by
        cases little <;> simp [write_layout, WordOrder.address] <;> omega
      simpa [disjoint] using ih (by omega) (by omega)

theorem write_eq (n : Nat) (little : Bool) (w : UInt64) (initial : Nat → UInt8) :
    write n little w initial =
    if little then (bigEndian w.toNat n).reverse else bigEndian w.toNat n := by
  apply List.ext_getElem
  · cases little <;> simp [write]
  · intro j h _
    have hj : j < n := by simpa [write] using h
    cases little with
    | true =>
      simpa [write, write_layout, WordOrder.address, bigEndian] using stored n true w initial n j hj (by omega)
    | false =>
      have k : n - 1 - j < n := by omega
      have index : n-1-(n-1-j) = j := by omega
      simpa [write, write_layout, WordOrder.address, bigEndian, List.getElem_reverse, index] using
        stored n false w initial n (n-1-j) k (by omega)

end RegScript.CSource.WordBytes
