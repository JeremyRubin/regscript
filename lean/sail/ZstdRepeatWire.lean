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

def RunForm.header (tag n : Nat) : RunForm → List Byte
  | .one => [BitVec.ofNat 8 (8*n+tag)]
  | .two => [BitVec.ofNat 8 (16*n+4+tag), BitVec.ofNat 8 (n/16)]
  | .three => [BitVec.ofNat 8 (16*n+12+tag), BitVec.ofNat 8 (n/16), BitVec.ofNat 8 (n/4096)]

theorem RunForm.headerLength (f : RunForm) (tag n : Nat) :
    (f.header tag n).length = f.width := by cases f <;> rfl

def RunForm.payload (f : RunForm) (n : Nat) (b : Byte) := f.header 1 n ++ [b, 0]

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

private def first (f : RunForm) (tag n : Nat) : Byte :=
  match f with
  | .one => BitVec.ofNat 8 (8*n+tag)
  | .two => BitVec.ofNat 8 (16*n+4+tag)
  | .three => BitVec.ofNat 8 (16*n+12+tag)

private theorem firstWidth (f : RunForm) (tag n : Nat) (plain : tag ≤ 1) :
    kind (first f tag n).toNat = tag ∧ plainWidth (first f tag n).toNat = f.width := by
  cases f
  · change kind ((8*n+tag)%256) = tag ∧ plainWidth ((8*n+tag)%256) = 1
    rw [kind, plainWidth, maskBit, show (8*n+tag)%256%8 = tag by omega,
      if_pos (by rcases (show tag = 0 ∨ tag = 1 by omega) with rfl|rfl <;> decide)]
    exact ⟨by omega, rfl⟩
  · change kind ((16*n+4+tag)%256) = tag ∧ plainWidth ((16*n+4+tag)%256) = 2
    rw [kind, plainWidth, maskBit, show (16*n+4+tag)%256%8 = 4+tag by omega,
      if_neg (by rcases (show tag = 0 ∨ tag = 1 by omega) with rfl|rfl <;> decide), format]
    omega
  change kind ((16*n+12+tag)%256) = tag ∧ plainWidth ((16*n+12+tag)%256) = 3
  rw [kind, plainWidth, maskBit, show (16*n+12+tag)%256%8 = 4+tag by omega,
      if_neg (by rcases (show tag = 0 ∨ tag = 1 by omega) with rfl|rfl <;> decide), format]
  omega

theorem headerAt {tag : Nat} {tail : List Byte} (plain : tag ≤ 1) (fits : n < f.capacity)
    (backed : ∀ i x, (f.header tag n ++ tail)[i]? = some x → (a (u 11 + i)).toNat = x.toNat) :
    kind (byte u a) = tag ∧ width u a = f.width ∧ literalCount u a = n := by
  have load (i : Nat) (x : Byte) (mem : (f.header tag n ++ tail)[i]? = some x) :
      readLE a 1 (u 11 + i) = x.toNat := by
    rw [readLE, backed i x mem]; simp [readLE]
  have desc : kind (byte u a) = tag ∧ width u a = f.width := by
    have head : byte u a = (first f tag n).toNat := load 0 (first f tag n) (by cases f <;> rfl)
    rw [width, head]
    exact firstWidth f tag n plain
  refine ⟨desc.1, desc.2, ?_⟩
  rw [literalCount, desc.2]
  cases f
  · change n < 32 at fits
    rw [if_pos (by decide), show byte u a = (8*n+tag)%256 from load 0 (BitVec.ofNat 8 (8*n+tag)) rfl]
    omega
  · change n < 4096 at fits
    rw [if_neg (by decide), if_neg (by decide), pairLength,
      show byte u a = (16*n+4+tag)%256 from load 0 (BitVec.ofNat 8 (16*n+4+tag)) rfl,
      show readLE a 1 (u 11+1) = n/16%256 from load 1 (BitVec.ofNat 8 (n/16)) rfl]
    omega
  change n < 1048576 at fits
  rw [if_neg (by decide), if_pos (by decide), pairLength,
    show byte u a = (16*n+12+tag)%256 from load 0 (BitVec.ofNat 8 (16*n+12+tag)) rfl,
    show readLE a 1 (u 11+1) = n/16%256 from load 1 (BitVec.ofNat 8 (n/16)) rfl,
    show readLE a 1 (u 11+2) = n/4096%256 from load 2 (BitVec.ofNat 8 (n/4096)) rfl]
  omega

theorem runAt (fits : n < f.capacity)
    (backed : ∀ i x, (f.payload n b)[i]? = some x → (a (u 11 + i)).toNat = x.toNat) :
    RunAt u a f n b := by
  obtain ⟨mode, header, count⟩ := headerAt (tag := 1) (tail := [b, 0]) (by decide) fits backed
  refine ⟨mode, header, count, ?_, ?_⟩
  · rw [header]
    exact backed f.width b (by cases f <;> rfl)
  rw [sequenceByte, used, cost, mode, if_neg (by decide), header, readLE,
    backed (f.width+1) 0 (by cases f <;> rfl)]
  rfl

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
