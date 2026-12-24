import RegScript.CSource.Memory.Input
import RegScript.BankPlan
import RegScript.CSource.Directory.Placement

namespace RegScript.ReleaseDirectory
open RestrictedC.Verifier.Batch (InitialCount)
open CSource

/-- The C division guard checks the product before multiplying it. An
accepted prefix keeps every intermediate offset and product below 2³². -/
private theorem nativeBank_eq (used code cap : Nat) (array : Bool) (hu : used ≤ 520000) :
    DequeBanks.plan.bank used code cap array = placeBank used code cap array := by
  have input : (code ≠ 0 ∧ code ≤ 2*520 ∧ cap ≠ 0) ↔
      (0 < code ∧ code ≤ 1040 ∧ 0 < cap) := by omega
  rw [DequeBanks.fields]
  unfold placeBank
  simp only [DequeBanks.Plan.bank, input]
  by_cases valid : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · by_cases fixed : code ≤ 520
    · have neg : ¬ code > 520 := by omega
      have bound : cap ≤ (520000-used)/code ↔ used + cap*code ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le valid.1]; omega
      cases array <;> simp [guard, valid, fixed, neg, bound, DequeBanks.Plan.initial,
        InitialCount.value, Nat.ne_of_gt valid.2.2]
    · have var : code > 520 := by omega
      have bound : cap ≤ (520000-used)/(code-520+2) ↔ used + cap*(code-520+2) ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      cases array <;> simp [guard, valid, fixed, var, bound, DequeBanks.Plan.initial,
        InitialCount.value, Nat.ne_of_gt valid.2.2]
  · simp [guard, valid, failure]

theorem place_eq (used code cap : Nat) (hu : used ≤ 520000) :
    DequeBanks.make used code cap = place used code cap := by
  dsimp only [DequeBanks.make,place]
  rw [nativeBank_eq _ _ _ _ hu, show DequeBanks.plan.arrayFlag = 2048 by rw [DequeBanks.fields]]

private theorem bank_step_bound {used code cap : Nat} {b : Bank} (ok : place used code cap = some b) :
    used + cap*b.stride ≤ 520000 := by
  obtain ⟨off,capacity,admitted,_⟩ := place_ok ok
  simpa [Bank.endOffset,off,capacity,Nat.mul_comm] using admitted.2.2.2.2

/-- Read both words from the same physical span before placing a bank.
A zero capacity or a failed placement terminates the loop immediately. -/
def readBanks (memory : Bytes) : Nat → Nat → Reader → Option (List Bank × Nat × Reader)
  | 0, used, r => some ([],used,r)
  | count+1, used, r => do
    let (code,r) ← Reader.word? memory r
    let (cap,r) ← Reader.word? memory r
    let bank ← DequeBanks.make used code cap
    let (banks,stop,r) ← readBanks memory count (used + cap*bank.stride) r
    return (bank :: banks,stop,r)

/-- Every successful iteration preserves both the original input span
and the arena bound. The next parser observes the precise suffix. -/
theorem banks_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (count used : Nat) (room : used ≤ 520000)
    {f : List Bank × Nat × Reader → Option α} {g : List Bank × Nat × Wire → Option α}
    (step : ∀ bs n next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (bs,n,next) = g (bs,n,next.wire memory)) :
    (readBanks memory count used r >>= f) =
      (bankTable Header.readU32 place count used (r.wire memory) >>= g) := by
  induction count generalizing used r f g with
  | zero => exact step [] used r live rfl
  | succ n ih =>
    rw [readBanks,bankTable]
    simp only [bind,Option.bind_assoc]
    apply Reader.word_bind live
    intro code t ht same
    dsimp only
    apply Reader.word_bind ht
    intro cap u hu span
    dsimp only
    rw [place_eq used code cap room]
    cases shape : place used code cap with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      apply ih hu _ (bank_step_bound shape)
      intro bs stop next valid stays
      exact step (b::bs) stop next valid (stays.trans (span.trans same))

end RegScript.ReleaseDirectory
