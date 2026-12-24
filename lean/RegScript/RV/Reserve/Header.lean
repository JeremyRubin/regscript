import RegScript.RV.Reserve.Declared

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem result_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 79 s =
      if s 10 = 0 then execute a code k 26 s else execute a code k 80 s := by rfl

private theorem flag_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 80 s =
      .read 1 (a.plus (s 2) 55) fun b =>
      let sentinel := a.plus 0 (2^64-1)
      let x := a.left b 56
      let t := put (put (put s 10 b) 11 sentinel) 12 x
      .write 4 (a.plus (s 2) 20) (a.low sentinel) <|
        if a.signedKey x < a.signedKey 0 then execute a code k 91 t else execute a code k 85 t := by rfl

private theorem default_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 85 s =
      let h := a.mask (s 10) 127
      let t := put s 27 h
      if h ≥ s 22 then execute a code k 101 t else execute a code k 87 t := by rfl

private theorem drive_default {s : Registers} {m : RAM} {f src : Nat} {b : Byte} {tail : List Byte}
    (k : Nat) (reader : Reader m f src 1 tail) (head : s 10 = b.val) (sp : s 2 = f)
    (cut : s 22 = 63) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7)
    (value : s 11 = 2^64-1) (word : readLE m 4 (f+20) = 2^32-1) :
    Parsed s m f k (counts (b.val%128) none tail) ((execute rv code (k+31) 85 s).drive m) := by
  rw [default_step rv s (k+29),head,cut,
    show rv.mask b.val 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7]
  refine Parsed.prepend (t := put s 27 (b.val%128)) ((held (.refl _)).put (.inr rfl))
    (fun _ _ => rfl) ?_
  by_cases large : b.val%128 ≥ 63
  · rw [if_pos large]
    exact extended k ⟨large,by omega⟩ reader sp sentinel seven rfl (by rw [word]; rfl) (by simp)
  rw [if_neg large]
  exact Parsed.weaken (by omega : k ≤ k+28)
    (compact (k+28) tail (by omega) sentinel value (by simp))

private theorem drive_flag {s : Registers} {m : RAM} {f src : Nat} {b : Byte} {tail : List Byte}
    (k : Nat) (reader : Reader m f src 1 tail) (head : readLE m 1 (f+55) = b.val)
    (sp : s 2 = f) (cut : s 22 = 63) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7)
    (limit : s 25 = blockLimit) :
    Parsed s m f k (amount (b::tail)) ((execute rv code (k+98) 80 s).drive m) := by
  have room := reader.room
  rw [flag_step rv s (k+93),sp,show rv.plus f 55 = f+55 from Nat.mod_eq_of_lt (by omega),
    show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega),Trace.drive,head,Trace.drive,amount_eq]
  let t := put (put (put s 10 b.val) 11 (2^64-1)) 12 (rv.left b.val 56)
  let after := storeLE m 4 (f+20) (2^32-1)
  have hold : Held s t := (((held (.refl _)).put (.inl rfl)).put (.inl rfl)).put (.inl rfl)
  have keep : Scratch f m after := fun _ _ => store_outside _ _ _ _ _ (by omega)
  have safe := reader.store (2^32-1)
  refine Parsed.prepend hold keep ?_
  by_cases low : b.val < 128
  · rw [if_pos low,if_neg (mt (negative b).mp (fun h => h low))]
    exact Parsed.weaken (by omega : k ≤ k+62) (drive_default (k+62) safe rfl sp cut sentinel seven
      rfl (read_store _ _ _ _ (by decide)))
  rw [if_neg low,if_pos ((negative b).mpr low)]
  exact drive_declared k safe sp cut sentinel seven limit ((read_away _ _ _ _ _ _ (by omega)).trans head)

/-- Inlined directory header parsing, including malformed declarations
and the optional routine count after the contribution. -/
theorem drive_header {s : Registers} {m : RAM} {f src : Nat} {wire : List Byte} (k : Nat)
    (room : f+160 < 2^64) (sp : s 2 = f) (ptr : s 11 = src) (size : s 12 = wire.length)
    (safe : src < 2^64) (len : wire.length < 2^64) (data : Backed m f src wire)
    (cut : s 22 = 63) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7) (limit : s 25 = blockLimit) :
    Parsed s m f k (amount wire) ((execute rv code (k+118) 72 s).drive m) := by
  obtain ⟨j, t, after, fuel, run, hold, keep, ret, rest⟩ :=
    drive_lead (k+99) room sp ptr size safe len data
  rw [run, show j = j-99+98+1 by omega, result_step, ret]
  cases wire with
  | nil =>
    rw [if_pos (by rfl)]
    exact Parsed.reject (by omega) (held hold) keep
  | cons b tail =>
    rw [if_neg (by simp)]
    obtain ⟨head, reader⟩ := rest b tail rfl
    refine Parsed.prepend (held hold) keep (Parsed.weaken (by omega : k ≤ j-99) ?_)
    exact drive_flag _ reader head ((hold 2 (by decide) rfl).trans sp)
      ((hold 22 (by decide) rfl).trans cut) ((hold 23 (by decide) rfl).trans sentinel)
      ((hold 24 (by decide) rfl).trans seven) ((hold 25 (by decide) rfl).trans limit)

end RegScript.RVReserve
