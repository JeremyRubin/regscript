import RegScript.RVRam
import RegScript.RVCharge

namespace RegScript.RVCharge
open RV64 CSource.Charge

def counters (mem : RAM) (p : Nat) (w : Work) :=
  readLE mem 4 (p+16) = w.spent.toNat ∧ readLE mem 4 (p+20) = w.remaining.toNat

private theorem post {mem : RAM} {p : Nat} {w next : Work} {ok : Bool}
    (initial : counters mem p w) (reject : ok = false → next = w) :
    let after := applyStores (events p w ok next) mem
    counters after p next ∧ (ok = false → after = mem) ∧
      ∀ a, a < p+16 ∨ p+24 ≤ a → after a = mem a := by
  cases ok
  · rw [reject rfl]
    exact ⟨initial, fun _ => rfl, fun _ _ => rfl⟩
  · let first := storeLE mem 4 (p+16) next.spent.toNat
    let last := storeLE first 4 (p+20) next.remaining.toNat
    change counters last p next ∧ _ ∧ ∀ a, _ → last a = mem a
    refine ⟨⟨?_, read_store first 4 _ _ next.remaining.toNat_lt⟩, by simp, ?_⟩
    · refine Eq.trans (b := readLE first 4 (p+16)) ?_ ?_
      · exact read_same _ _ (fun i _ hi => store_outside first _ _ _ i (by omega))
      · exact read_store mem 4 _ _ next.spent.toNat_lt
    · intro a h
      exact (store_outside first 4 (p+20) _ a (by omega)).trans
        (store_outside mem 4 (p+16) _ a (by omega))

/-- No load responses are supplied during execution. Only the two
initial little-endian fields matter. Rejection preserves the entire
memory and success preserves all bytes outside the two counters. -/
theorem drive_debit (r : Registers) (w : Work) {mem : RAM} {p n : Nat}
    (room : p + 24 ≤ 2^64) (arg : n < 2^64) (initial : counters mem p w) :
    ∃ ok next after, debit n w = some (ok, next) ∧
      (call debitBytes 10 p n r).drive mem = (.ret ok.toNat, after) ∧
      counters after p next ∧ (ok = false → after = mem) ∧
      ∀ a, a < p+16 ∨ p+24 ≤ a → after a = mem a := by
  obtain ⟨ok, next, spec, matchTrace⟩ := call_debit r w room arg
  have reads : consistent (events p w ok next) mem := by
    cases ok <;> simp [events, consistent, initial.1, initial.2]
  refine ⟨ok, next, _, spec, matches_drive matchTrace reads, post initial ?_⟩
  intro refused
  rw [refused, debit_eq] at spec
  split at spec <;> simp_all

theorem drive_repeat (r : Registers) (w : Work) (len : UInt8) {mem : RAM} {p : Nat}
    (room : p + 24 ≤ 2^64) (initial : counters mem p w) :
    ∃ ok next after, chargeRepeat .word64 len w = some (ok, next) ∧
      (call chargeRepeatBytes 12 p len.toNat r).drive mem = (.ret ok.toNat, after) ∧
      counters after p next ∧ (ok = false → after = mem) ∧
      ∀ a, a < p+16 ∨ p+24 ≤ a → after a = mem a := by
  obtain ⟨ok, next, spec, matchTrace⟩ := call_repeat r w len room
  by_cases empty : len.toNat = 0
  · rw [if_pos empty] at matchTrace
    rw [repeat_eq, VM.CControl.charge_correct] at spec
    simp [empty] at spec
    obtain ⟨rfl, rfl⟩ := spec
    exact ⟨false, w, mem, by simp [repeat_eq, VM.CControl.charge_correct, empty],
      matches_drive matchTrace (by trivial : consistent [] mem), initial, fun _ => rfl, fun _ _ => rfl⟩
  rw [if_neg empty] at matchTrace
  have reads : consistent (events p w ok next) mem := by
    cases ok <;> simp [events, consistent, initial.1, initial.2]
  refine ⟨ok, next, _, spec, matches_drive matchTrace reads, post initial ?_⟩
  intro refused
  rw [refused, repeat_eq] at spec
  dsimp only at spec
  split at spec <;> simp_all

end RegScript.RVCharge
