import RegScript.RV.Reserve.Lead

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def amount (wire : List Byte) := (readHeader wire).map (·.1.declared)

def declared (tail : List Byte) : Option (Option Nat) := do
  let (n, rest) ← Header.readU32 tail
  if n ≤ blockLimit ∧ ¬rest.isEmpty then some (some n) else none

private theorem flags : ∀ b : Byte,
    (rv.signedKey (rv.left b.val 56) < rv.signedKey 0 ↔ ¬b.val < 128) ∧
    (b.val &&& 128 = 0 ↔ b.val < 128) := by decide +kernel

theorem negative (b : Byte) :
    rv.signedKey (rv.left b.val 56) < rv.signedKey 0 ↔ ¬b.val < 128 := (flags b).1

/-- Project out the contribution, retaining the distinction between
a missing declaration and a rejected header. -/
theorem amount_eq (b : Byte) (tail : List Byte) :
    amount (b :: tail) = if 64 < b.val%128 then none else
      if b.val < 128 then (if tail.isEmpty then none else some none) else declared tail := by
  by_cases bad : 64 < b.val%128
  · simp [amount, readHeader, bad]
  by_cases low : b.val < 128
  · cases tail <;> simp [amount, readHeader, bad, low]
  rw [amount, ← Header.read_header_eq]
  open RestrictedC.Verifier.Walk in
    simp only [Header.nativeHeader, HeaderRules.read, headerRules, Header.read_u32_eq, (flags b).2,
      show b.val &&& 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7,
      gt_iff_lt, bad, low, if_false, declared]
  cases ok : Header.readU32 tail with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    by_cases cap : n ≤ blockLimit
    · have ne : n ≠ 2^32-1 := by unfold blockLimit at cap; omega
      cases rest <;> simp [-Option.map_eq_some_iff, Option.filter_some, blockLimit, RestrictedC.Verifier.Walk.HeaderRules.sentinel,
        show n ≤ 4000000 from cap, show n ≠ 4294967295 from ne] <;> rfl
    · simp [Option.filter_some, cap, show ¬n ≤ 4000000 from cap]

def raw (value : Option Nat) := value.getD (2^64-1)

/-- Reach the moves that restore the caller's arguments, or branch to
the rejection epilogue. Only successful headers owe a contribution. -/
def Parsed (s : Registers) (m : RAM) (f k : Nat) (answer : Option (Option Nat))
    (run : Trace × RAM) : Prop :=
  ∃ j t after, k ≤ j ∧ run =
      (execute rv code j (if answer.isSome then 82 else 101) t).drive after ∧
    Restores s t ∧ Scratch f m after ∧
    ∀ v, answer = some v → t 11 = raw v ∧ (∀ n, v = some n → n ≤ blockLimit)

theorem Parsed.reject {s t : Registers} {m after : RAM} {f k j : Nat}
    (fuel : k ≤ j) (hold : Restores s t) (keep : Scratch f m after) :
    Parsed s m f k none ((execute rv code j 101 t).drive after) :=
  ⟨j, t, after, fuel, rfl, hold, keep, by simp⟩

theorem Parsed.prepend {s t : Registers} {m after : RAM} {f k : Nat} {answer run}
    (hold : Restores s t) (keep : Scratch f m after)
    (done : Parsed t after f k answer run) : Parsed s m f k answer run := by
  obtain ⟨j, u, final, fuel, step, prot, spare, value⟩ := done
  exact ⟨j, u, final, fuel, step, fun i hi hv => (prot i hi hv).trans (hold i hi hv),
    keep.trans spare, value⟩

theorem stable {s t : Registers} (hold : Restores s t) {i v : Nat} (ok : volatile i = true) :
    Restores s (put t i v) := by
  intro j ne hj
  rw [put, if_neg (show j ≠ i from fun h => by subst j; rw [ok] at hj; contradiction)]
  exact hold j ne hj

private theorem check_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 79 s =
      .read 8 (a.plus (s 2) 16) fun len =>
      .read 8 (a.plus (s 2) 24) fun pos =>
      let t := put (put s 14 len) 15 pos
      if pos ≥ len then execute a code k 101 t else execute a code k 82 t := by rfl

theorem drive_remaining {s : Registers} {m : RAM} {f len : Nat} {tail : List Byte}
    {v : Option Nat} (k : Nat)
    (room : f+128 < 2^64) (sp : s 2 = f)
    (size : readLE m 8 (f+16) = len) (left : readLE m 8 (f+24) < len ↔ ¬tail.isEmpty)
    (value : s 11 = raw v) (cap : ∀ n, v = some n → n ≤ blockLimit) :
    Parsed s m f k (if tail.isEmpty then none else some v) ((execute rv code (k+3) 79 s).drive m) := by
  rw [check_step, sp, show rv.plus f 16 = f+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus f 24 = f+24 from Nat.mod_eq_of_lt (by omega), Trace.drive, size, Trace.drive]
  let t := put (put s 14 len) 15 (readLE m 8 (f+24))
  have hold : Restores s t := stable (stable (.refl _) rfl) rfl
  dsimp only
  by_cases last : tail.isEmpty
  · rw [if_pos last, if_pos (Nat.le_of_not_gt (mt left.mp (fun h => h last)))]
    exact Parsed.reject (Nat.le_refl _) hold (fun _ _ => rfl)
  rw [if_neg last, if_neg (Nat.not_le.mpr (left.mpr last))]
  refine ⟨k, t, m, Nat.le_refl _, rfl, hold, fun _ _ => rfl, ?_⟩
  intro y eq
  rw [← Option.some.inj eq]
  exact ⟨value, cap⟩

end RegScript.RVReserve
