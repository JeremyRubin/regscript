import RegScript.WordEncoding
import ZstdBlockSequence

/-! All three raw/RLE literal header widths are legal for a count that
  fits the selected width. A wider form need not be the shortest. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive RunForm where
  | one | two | three

def RunForm.width : RunForm → Nat
  | .one => 1
  | .two => 2
  | .three => 3

def RunForm.capacity : RunForm → Nat
  | .one => 32
  | .two => 4096
  | .three => 1048576

def RunForm.payload (n : Nat) (b : Byte) : RunForm → List Byte
  | .one => [BitVec.ofNat 8 (8*n+1), b, 0]
  | .two => [BitVec.ofNat 8 (16*n+5), BitVec.ofNat 8 (n/16), b, 0]
  | .three => [BitVec.ofNat 8 (16*n+13), BitVec.ofNat 8 (n/16), BitVec.ofNat 8 (n/4096), b, 0]

theorem RunForm.bounds (f : RunForm) : 1 ≤ f.width ∧ f.width ≤ 3 := by
  cases f <;> decide

theorem RunForm.payloadLength (f : RunForm) (n : Nat) (b : Byte) :
    (f.payload n b).length = f.width+2 := by cases f <;> rfl

namespace Block

variable {u : Registers} {a : RAM} {f : RunForm} {n : Nat} {b : Byte}

structure RunAt (u : Registers) (a : RAM) (f : RunForm) (n : Nat) (b : Byte) : Prop where
  mode : kind (byte u a) = 1
  header : width u a = f.width
  count : literalCount u a = n
  symbol : (a (u 11+width u a)).toNat = b.toNat
  last : sequenceByte u a = 0

private theorem maskBit (x : Nat) : x &&& 4 = x%8 &&& 4 := by
  rw [show x &&& 4 = x &&& ((2^3-1) &&& 4) from rfl,
    ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]

private def first (f : RunForm) (n : Nat) : Byte :=
  match f with
  | .one => BitVec.ofNat 8 (8*n+1)
  | .two => BitVec.ofNat 8 (16*n+5)
  | .three => BitVec.ofNat 8 (16*n+13)

private theorem firstWidth (f : RunForm) (n : Nat) :
    kind (first f n).toNat = 1 ∧ plainWidth (first f n).toNat = f.width := by
  cases f
  · change kind ((8*n+1)%256) = 1 ∧ plainWidth ((8*n+1)%256) = 1
    rw [kind, plainWidth, maskBit, show (8*n+1)%256%8 = 1 by omega, if_pos (by decide)]
    exact ⟨by omega, rfl⟩
  · change kind ((16*n+5)%256) = 1 ∧ plainWidth ((16*n+5)%256) = 2
    rw [kind, plainWidth, maskBit, show (16*n+5)%256%8 = 5 by omega, if_neg (by decide), format]
    omega
  change kind ((16*n+13)%256) = 1 ∧ plainWidth ((16*n+13)%256) = 3
  rw [kind, plainWidth, maskBit, show (16*n+13)%256%8 = 5 by omega, if_neg (by decide), format]
  omega

theorem runAt (fits : n < f.capacity)
    (backed : ∀ i x, (f.payload n b)[i]? = some x → (a (u 11 + i)).toNat = x.toNat) :
    RunAt u a f n b := by
  have load (i : Nat) (x : Byte) (mem : (f.payload n b)[i]? = some x) :
      readLE a 1 (u 11 + i) = x.toNat := by
    rw [readLE, backed i x mem]; simp [readLE]
  have desc : kind (byte u a) = 1 ∧ width u a = f.width := by
    have head : byte u a = (first f n).toNat := load 0 (first f n) (by cases f <;> rfl)
    rw [width, head]
    exact firstWidth f n
  refine ⟨desc.1, desc.2, ?_, ?_, ?_⟩
  · rw [literalCount, desc.2]
    cases f
    · change n < 32 at fits
      rw [if_pos (by decide), show byte u a = (8*n+1)%256 from load 0 (BitVec.ofNat 8 (8*n+1)) rfl]
      omega
    · change n < 4096 at fits
      rw [if_neg (by decide), if_neg (by decide), pairLength,
        show byte u a = (16*n+5)%256 from load 0 (BitVec.ofNat 8 (16*n+5)) rfl,
        show readLE a 1 (u 11+1) = n/16%256 from load 1 (BitVec.ofNat 8 (n/16)) rfl]
      omega
    change n < 1048576 at fits
    rw [if_neg (by decide), if_pos (by decide), pairLength,
      show byte u a = (16*n+13)%256 from load 0 (BitVec.ofNat 8 (16*n+13)) rfl,
      show readLE a 1 (u 11+1) = n/16%256 from load 1 (BitVec.ofNat 8 (n/16)) rfl,
      show readLE a 1 (u 11+2) = n/4096%256 from load 2 (BitVec.ofNat 8 (n/4096)) rfl]
    omega
  · rw [desc.2]
    exact backed f.width b (by cases f <;> rfl)
  rw [sequenceByte, used, cost, desc.1, if_neg (by decide), desc.2]
  exact load (f.width+1) 0 (by cases f <;> rfl)

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
