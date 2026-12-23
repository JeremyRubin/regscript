import RegScript.Header

namespace RegScript.RVReserve
open Compute

def amount (wire : List Byte) := (readHeader wire).map (·.1.declared)

/-- Only an extended header needs a routine byte. The pair (7,7)
uses the escape code and therefore has no packed representation. -/
def counts (h : Nat) (value : Option Nat) (tail : List Byte) : Option (Option Nat) :=
  if h < 63 then some value else
    match tail with
    | [] => none
    | n :: _ =>
      let banks := h - 63
      if 7 < banks ∨ 8 ≤ n.val ∨ (banks = 7 ∧ n.val = 7) then some value else none

def declared (h : Nat) (tail : List Byte) : Option (Option Nat) := do
  let (n, rest) ← Header.readU32 tail
  if n ≤ blockLimit then counts h (some n) rest else none

theorem counts_eq (h : Nat) (v : Option Nat) (tail : List Byte) :
    (readCounts h v tail).map (·.1.declared) = counts h v tail := by
  cases tail <;> simp only [readCounts, counts, guard, bind, pure, failure] <;>
    repeat' first | rfl | split | omega

/-- Project out the contribution while retaining header rejection
for truncated or noncanonical count encodings. -/
theorem amount_eq (b : Byte) (tail : List Byte) :
    amount (b :: tail) = if b.val < 128 then counts (b.val%128) none tail
      else declared (b.val%128) tail := by
  rw [amount, ← Header.read_header_eq]
  open RestrictedC.Verifier.Walk in
    simp only [Header.nativeHeader, HeaderRules.contribution, Header.read_u32_eq,
      show headerRules.bankMask = 127 from rfl, show headerRules.declaredBit = 128 from rfl,
      show b.val &&& 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7,
      show (b.val &&& 128 = 0 ↔ b.val < 128) from
        (by decide +kernel : ∀ x : Byte, x.val &&& 128 = 0 ↔ x.val < 128) b, bind]
  by_cases low : b.val < 128
  · simp [low, Header.nativeCounts_eq, counts_eq]
  simp only [low, if_false, declared, bind, show 4000000 = blockLimit from rfl]
  cases parsed : Header.readU32 tail with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    by_cases cap : n ≤ blockLimit
    · have distinct : n ≠ RestrictedC.Verifier.Walk.headerRules.sentinel := by
        change n ≠ 4294967295
        unfold blockLimit at cap; omega
      simp [Option.filter_some, cap, Header.nativeCounts_eq, counts_eq,
        distinct]
    · simp [Option.filter_some, cap]

end RegScript.RVReserve
