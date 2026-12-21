import RegScript.RV.Reserve.Declared

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem result_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 63 s =
      if s 10 = 0 then execute a code k 101 s else execute a code k 64 s := by rfl

private theorem banks_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 64 s =
      .read 1 (a.plus (s 2) 39) fun b =>
      .write 4 (a.plus (s 2) 32) (a.low (s 18)) <|
        let banks := a.mask b 127
        let t := put (put s 10 b) 11 banks
        if s 21 < banks then execute a code k 101 t else execute a code k 68 t := by rfl

private theorem flag_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 68 s =
      let x := a.left (s 10) 56
      let t := put s 10 x
      if a.signedKey x < a.signedKey 0 then execute a code k 72 t else execute a code k 70 t := by rfl

private theorem default_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 70 s = execute a code k 79 (put s 11 (a.plus 0 (2^64-1))) := by rfl

theorem Parsed.weaken {s : Registers} {m : RAM} {f k j : Nat} {answer run}
    (le : k ≤ j) (done : Parsed s m f j answer run) : Parsed s m f k answer run := by
  obtain ⟨a, b, c, ge, more⟩ := done
  exact ⟨a, b, c, Nat.le_trans le ge, more⟩

private theorem drive_banks {s : Registers} {m : RAM} {f src : Nat} {b : Byte} {tail : List Byte}
    (k : Nat) (reader : Reader m f src 1 tail) (head : readLE m 1 (f+39) = b.val)
    (sp : s 2 = f) (limit : s 20 = blockLimit+1) (banks : s 21 = 64) :
    Parsed s m f k (amount (b::tail)) ((execute rv code (k+70) 64 s).drive m) := by
  have room := reader.room
  rw [banks_step rv s (k+66), sp, banks,
    show rv.plus f 39 = f+39 from Nat.mod_eq_of_lt (by omega),
    show rv.plus f 32 = f+32 from Nat.mod_eq_of_lt (by omega), Trace.drive, head, Trace.drive,
    amount_eq]
  dsimp only
  rw [show rv.mask b.val 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7]
  let u := put (put s 10 b.val) 11 (b.val%128)
  let after := storeLE m 4 (f+32) (rv.low (s 18))
  have hold : Restores s u := stable (stable (.refl _) rfl) rfl
  have keep : Scratch f m after := fun _ _ => store_outside _ _ _ _ _ (by omega)
  by_cases high : 64 < b.val%128
  · rw [if_pos high, if_pos high]
    exact Parsed.reject (by omega) hold keep
  rw [if_neg high, if_neg high, flag_step rv u (k+64), show u 10 = b.val from rfl]
  let t := put u 10 (rv.left b.val 56)
  have safe := reader.store (rv.low (s 18))
  dsimp only
  by_cases low : b.val < 128
  · rw [if_neg (mt (negative b).mp (fun h => h low)), if_pos low, default_step rv t (k+59+3)]
    let v := put t 11 (rv.plus 0 (2^64-1))
    refine Parsed.prepend (t := v) (stable (stable hold rfl) rfl) keep ?_
    refine Parsed.weaken (by omega : k ≤ k+59) (drive_remaining (s := v) (v := none) (k+59)
      room sp safe.size ?_ rfl (by simp))
    rw [safe.cursor]
    cases tail <;> simp
  rw [if_pos ((negative b).mpr low), if_neg low]
  exact Parsed.prepend (t := t) (stable hold rfl) keep (drive_declared k safe sp limit)

/-- Inlined read_deque_header on the real reader frame, including both
linked calls and every malformed or truncated prefix. -/
theorem drive_header {s : Registers} {m : RAM} {f src : Nat} {wire : List Byte} (k : Nat)
    (room : f+128 < 2^64) (sp : s 2 = f) (ptr : s 11 = src) (size : s 14 = wire.length)
    (fits : ∀ i, i = 10 ∨ i = 12 ∨ i = 13 → s i < 2^64)
    (safe : src < 2^64) (len : wire.length < 2^64) (data : Backed m f src wire)
    (limit : s 20 = blockLimit+1) (banks : s 21 = 64) :
    Parsed (savedArgs s) m f k (amount wire) ((execute rv code (k+93) 53 s).drive m) := by
  obtain ⟨j, t, after, fuel, run, hold, keep, ret, rest⟩ :=
    drive_lead (k+71) room sp ptr size fits safe len data
  rw [run, show j = j-71+70+1 by omega, result_step, ret]
  cases wire with
  | nil =>
    rw [if_pos (by rfl)]
    exact Parsed.reject (by omega) hold keep
  | cons b tail =>
    rw [if_neg (by simp)]
    obtain ⟨head, reader⟩ := rest b tail rfl
    refine Parsed.prepend hold keep (Parsed.weaken (by omega : k ≤ j-71) ?_)
    exact drive_banks _ reader head ((hold 2 (by decide) rfl).trans sp)
      ((hold 20 (by decide) rfl).trans limit) ((hold 21 (by decide) rfl).trans banks)

end RegScript.RVReserve
