import RegScript.RV.Emit.Service
import RegScript.RV.Emit.PagedRepeat

namespace RegScript.RVEmitLiterals
open RV64 FourHNative
open RVCopyLiterals (Host fill)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {host : Host} {visit : Visitor} {visitor : Nat} {r s : Registers} {m : RAM}
    {sp out lit remaining n left src dst fuel resumeFuel calls : Nat}

/-- Service the memory transfer precisely when the linked program issues
one. A one-byte copy keeps the instruction budget and makes no call. -/
theorem service_raw (valid : Valid host visit (r 1) visitor)
    (loop : Loop r sp out lit remaining s) (piece : s 20 = n) (target : s 10 = dst)
    (enough : n ≤ left) (small : left < 2^31) (record : lit+16 ≤ 2^64)
    (room : dst+n ≤ 2^64) (input : src+n < 2^64)
    (apart : n ≠ 1 → dst+n ≤ src ∨ src+n ≤ dst)
    (separate : dst+n ≤ lit ∨ lit+16 ≤ dst)
    (source : readLE m 8 lit = src) (count : readLE m 4 (lit+12) = left)
    (entryFuel : 12 ≤ fuel) (reserve : 7 ≤ resumeFuel) (budget : 1 ≤ calls) :
    let after := storeLE (storeLE (copyBytes m src dst n) 8 lit (src+n)) 4 (lit+12) (left-n)
    ∃ t k j, min (resumeFuel-7) (fuel-12) ≤ k ∧ calls-1 ≤ j ∧
      Loop r sp out lit remaining t ∧ t 20 = n ∧
      service host visit (r 1) visitor resumeFuel calls ((execute rv code fuel 86 s).drive m) =
        service host visit (r 1) visitor resumeFuel j ((execute rv code k 206 t).drive after) := by
  intro after
  by_cases one : n = 1
  · obtain ⟨t, step, keep, len⟩ :=
      drive_raw (fuel-12) valid.hostOk loop piece target enough small record room input
        apart separate source count
    rw [if_pos one, Nat.sub_add_cancel entryFuel] at step
    refine ⟨t, fuel-12, calls, Nat.min_le_right .., by omega, keep, len, ?_⟩
    rw [step]
  · obtain ⟨a, transfer⟩ := raw_call loop piece one record source
    obtain ⟨t, step, keep, len⟩ :=
      drive_raw (resumeFuel-7) valid.hostOk loop piece target enough small record room input
        apart separate source count
    rw [if_neg one, Nat.sub_add_cancel reserve, transfer (resumeFuel-7+7)] at step
    refine ⟨t, resumeFuel-7, calls-1, Nat.min_le_left .., by omega, keep, len, ?_⟩
    have hit := transfer (fuel-5)
    rw [Nat.sub_add_cancel (by omega : 5 ≤ fuel)] at hit
    rw [hit, show calls = calls-1+1 by omega, service_memory _ _ valid (.inl rfl), step]
    rw [Nat.add_sub_cancel]

theorem service_repeat (valid : Valid host visit (r 1) visitor)
    (loop : Loop r sp out lit remaining s) (piece : s 20 = n) (target : s 10 = dst)
    (enough : n ≤ left) (small : left < 2^31) (record : lit+16 ≤ 2^64)
    (room : dst+n ≤ 2^64) (separate : dst+n ≤ lit ∨ lit+16 ≤ dst)
    (source : readLE m 8 lit = src) (count : readLE m 4 (lit+12) = left)
    (entryFuel : 5 ≤ fuel) (reserve : 4 ≤ resumeFuel) (budget : 1 ≤ calls) :
    let after := storeLE (fill m src dst n) 4 (lit+12) (left-n)
    ∃ t, Loop r sp out lit remaining t ∧ t 20 = n ∧
      service host visit (r 1) visitor resumeFuel calls ((execute rv code fuel 80 s).drive m) =
        service host visit (r 1) visitor resumeFuel (calls-1)
          ((execute rv code (resumeFuel-4) 206 t).drive after) := by
  intro after
  obtain ⟨a, transfer⟩ := repeat_call loop record source
  obtain ⟨t, step, keep, len⟩ :=
    drive_repeat (resumeFuel-4) valid.hostOk loop piece target enough small record room
      separate source count
  rw [Nat.sub_add_cancel reserve, transfer (resumeFuel-4+4)] at step
  refine ⟨t, keep, len, ?_⟩
  have hit := transfer (fuel-5)
  rw [Nat.sub_add_cancel entryFuel] at hit
  rw [hit, show calls = calls-1+1 by omega, service_memory _ _ valid (.inr rfl), step]
  rw [Nat.add_sub_cancel]

end RegScript.RVEmitLiterals
