import RegScript.SLHFields

namespace RegScript.VM.CurveP521

set_option exponentiation.threshold 600

/-- Range test for a P-521 coordinate. The ABI passes the nine unsigned
limbs most significant first. The top limb holds nine field bits. -/
@[export regscript_p521_limbs_canonical]
def canonical (hi w7 w6 w5 w4 w3 w2 w1 lo : UInt64) : Bool :=
  hi < 511 || (hi == 511 &&
    (w7 &&& w6 &&& w5 &&& w4 &&& w3 &&& w2 &&& w1 &&& lo) != 0xffffffffffffffff)

/-- The wire form of a coordinate uses 66 big-endian bytes. -/
def prime : Nat := 2^521 - 1

def limbsValue : List UInt64 → Nat
  | [] => 0
  | w :: rest => w.toNat * 2^(64*rest.length) + limbsValue rest

private abbrev maxLimb : UInt64 := 0xffffffffffffffff

private theorem and_max (x y : UInt64) :
    x &&& y = maxLimb ↔ x = maxLimb ∧ y = maxLimb := by
  simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and]
  change x.toBitVec &&& y.toBitVec = BitVec.allOnes 64 ↔
    x.toBitVec = BitVec.allOnes 64 ∧ y.toBitVec = BitVec.allOnes 64
  exact BitVec.and_eq_allOnes_iff

private theorem next_weight (n : Nat) : 2^(64*(n+1)) = 2^64 * 2^(64*n) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

private theorem limbs_lt (ws : List UInt64) : limbsValue ws < 2^(64*ws.length) := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    change w.toNat * 2^(64*rest.length) + limbsValue rest < 2^(64*(rest.length+1))
    rw [next_weight]
    calc
      _ < (w.toNat + 1) * 2^(64*rest.length) := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left ih _
      _ ≤ _ := Nat.mul_le_mul_right _ w.toNat_lt

private theorem limbs_max (ws : List UInt64) :
    limbsValue ws + 1 = 2^(64*ws.length) ↔ ∀ w ∈ ws, w = maxLimb := by
  induction ws with
  | nil => simp [limbsValue]
  | cons w rest ih =>
    have low := limbs_lt rest
    simp only [limbsValue, List.length_cons, next_weight, List.forall_mem_cons]
    by_cases max : w = maxLimb
    · subst w
      simp only [true_and, ← ih]
      change (18446744073709551615 * _ + _ + 1 = 18446744073709551616 * _) ↔ _
      omega
    · have small : w.toNat ≤ 2^64 - 2 := by
        have high := w.toNat_lt
        have ne : w.toNat ≠ 2^64-1 := fun eq => max (UInt64.toNat.inj eq)
        omega
      have := Nat.mul_le_mul_right (2^(64*rest.length)) small
      simp only [max, false_and, iff_false]
      omega

/-- Exact integer range for every possible tuple of nine machine words,
including high bits outside the 521-bit representation and p itself. -/
theorem canonical_iff (hi w7 w6 w5 w4 w3 w2 w1 lo : UInt64) :
    canonical hi w7 w6 w5 w4 w3 w2 w1 lo = true ↔
      limbsValue [hi,w7,w6,w5,w4,w3,w2,w1,lo] < prime := by
  let ws := [w7,w6,w5,w4,w3,w2,w1,lo]
  have low := limbs_lt ws
  have edge := limbs_max ws
  have n : ws.length = 8 := rfl
  rw [n] at low edge
  have full : (w7 &&& w6 &&& w5 &&& w4 &&& w3 &&& w2 &&& w1 &&& lo) = maxLimb ↔
      ∀ w ∈ ws, w = maxLimb := by simp [ws, and_max, and_assoc]
  change canonical hi w7 w6 w5 w4 w3 w2 w1 lo = true ↔ hi.toNat * 2^512 + limbsValue ws < prime
  have lt : hi < 511 ↔ hi.toNat < 511 := UInt64.lt_iff_toNat_lt
  have eq : hi = 511 ↔ hi.toNat = 511 := UInt64.toNat_inj.symm
  simp only [canonical, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    ← show maxLimb = 0xffffffffffffffff from rfl, lt, eq]
  unfold Ne
  rw [not_congr (full.trans edge.symm)]
  unfold prime
  omega

/-- Encode each lower limb as eight big-endian bytes. -/
def limbBytes (ws : List UInt64) : Bytes := ws.flatMap fun w => bigEndian w.toNat 8

private theorem limbBytes_len (ws : List UInt64) : (limbBytes ws).length = 8*ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change ((bigEndian w.toNat 8) ++ limbBytes rest).length = 8*(rest.length+1)
    simp [ih, Nat.mul_add, Nat.add_comm]

private theorem limbBytes_value (ws : List UInt64) : unsigned (limbBytes ws) = limbsValue ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [limbsValue]
    change unsigned ((bigEndian w.toNat 8) ++ limbBytes rest) = _
    rw [unsigned_append, unsigned_bigEndian w.toNat 8 w.toNat_lt, ih, limbBytes_len]
    congr 2
    rw [show (256:Nat) = 2^8 from rfl, ← Nat.pow_mul, ← Nat.mul_assoc]

/-- Two high bytes followed by eight full big-endian limbs are exactly the
66-byte wire representation. The high limb must fit in those first bytes. -/
theorem canonical_wire (hi w7 w6 w5 w4 w3 w2 w1 lo : UInt64) (fits : hi.toNat < 65536) :
    let bytes := bigEndian hi.toNat 2 ++ limbBytes [w7,w6,w5,w4,w3,w2,w1,lo]
    bytes.length = 66 ∧ (canonical hi w7 w6 w5 w4 w3 w2 w1 lo = true ↔ unsigned bytes < prime) := by
  dsimp only
  constructor
  · simp [limbBytes_len]
  · rw [canonical_iff, unsigned_append, limbBytes_len, limbBytes_value, unsigned_bigEndian _ _ fits]
    change (hi.toNat * 2^512 + _ < prime) ↔ hi.toNat * 256^64 + _ < prime
    rfl

end RegScript.VM.CurveP521
