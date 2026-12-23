import RegScript.RV.Reserve.Amount

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem choose (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 87 s =
      if s 11 ≠ s 23 then execute a code k 89 s else execute a code k 88 s := by rfl

theorem compact {s : Registers} {m : RAM} {f h : Nat} {v : Option Nat} (k : Nat)
    (tail : List Byte) (short : h < 63) (sentinel : s 23 = 2^64-1) (value : s 11 = raw v)
    (cap : ∀ n, v = some n → n ≤ blockLimit) :
    Parsed s m f k (counts h v tail) ((execute rv code (k+1) 87 s).drive m) := by
  unfold counts
  rw [if_pos short,choose,sentinel,value]
  have pc : (if raw v ≠ 2^64-1 then execute rv code k 89 s else execute rv code k 88 s) =
      execute rv code k (target (some v)) s := by
    cases v with
    | none => rfl
    | some n =>
      have small := cap n rfl
      unfold blockLimit at small
      rw [if_pos (show raw (some n) ≠ 2^64-1 from show n ≠ 2^64-1 by omega)]
      rfl
  rw [pc]
  exact ⟨k,s,m,by omega,rfl,held (.refl _),fun _ _ => rfl,
    fun _ h => Option.some.inj h ▸ And.intro value cap⟩

private theorem select (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 98 s =
      .read 1 (a.plus (s 2) 55) fun b =>
        let h := a.mask b 127
        let t := put (put s 10 b) 27 h
        if h < s 22 then execute a code k 87 t else execute a code k 101 t := by rfl

private theorem drive_select {m : RAM} {f src pos : Nat} {tail : List Byte} {s : Registers}
    {n : Nat} {b : Byte} (k : Nat) (reader : Reader m f src pos tail) (sp : s 2 = f)
    (cut : s 22 = 63) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7)
    (head : readLE m 1 (f+55) = b.val) (word : readLE m 4 (f+20) = n)
    (value : s 11 = n) (cap : n ≤ blockLimit) :
    Parsed s m f k (counts (b.val%128) (some n) tail) ((execute rv code (k+32) 98 s).drive m) := by
  have room := reader.room
  rw [select rv s (k+29),sp,cut,show rv.plus f 55 = f+55 from Nat.mod_eq_of_lt (by omega),
    Trace.drive,head,show rv.mask b.val 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7]
  let t := put (put s 10 b.val) 27 (b.val%128)
  have ok : Held s t := ((held (.refl _)).put (.inl rfl)).put (.inr rfl)
  have small : ∀ x, some n = some x → x ≤ blockLimit := by intro x eq; cases eq; exact cap
  refine Parsed.prepend ok (fun _ _ => rfl) ?_
  by_cases short : b.val%128 < 63
  · rw [if_pos short]
    exact Parsed.weaken (by omega : k ≤ k+28) (compact (k+28) tail short sentinel value small)
  rw [if_neg short]
  exact extended k ⟨by omega,by omega⟩ reader sp sentinel seven rfl
    (by rw [word,signed_small cap];rfl) small

private theorem status (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 95 s =
      if s 10 = 0 then execute a code k 26 s else execute a code k 96 s := by rfl

private theorem charge (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 96 s =
      .read 4 (a.plus (s 2) 20) fun n =>
        let t := put s 11 (a.signed 32 n)
        if s 25 < a.signed 32 n then execute a code k 26 t else execute a code k 98 t := by rfl

theorem drive_declared {m : RAM} {f src pos : Nat} {tail : List Byte} {s : Registers}
    {b : Byte} (k : Nat) (reader : Reader m f src pos tail) (sp : s 2 = f)
    (cut : s 22 = 63) (sentinel : s 23 = 2^64-1) (seven : s 24 = 7)
    (limit : s 25 = blockLimit) (head : readLE m 1 (f+55) = b.val) :
    Parsed s m f k (declared (b.val%128) tail) ((execute rv code (k+93) 91 s).drive m) := by
  obtain ⟨j, t, after, fuel, step, hold, keep, ret, fields⟩ := drive_uleb (k+35) reader sp
  rw [step, show j = (j-35)+32+2+1 by omega, status, ret]
  cases parsed : Header.readU32 tail with
  | none =>
    rw [show declared (b.val%128) tail = none by simp [declared, parsed], if_pos (by rfl)]
    exact Parsed.reject (by omega) (held hold) keep
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    obtain ⟨amount, same, next, remaining⟩ := fields _ _ parsed
    have room := reader.room
    have stack := (hold 2 (by decide) rfl).trans sp
    rw [if_neg (by simp), charge, stack, (hold 25 (by decide) rfl).trans limit,
      show rv.plus f 20 = f+20 from Nat.mod_eq_of_lt (by omega), Trace.drive, amount]
    by_cases cap : n ≤ blockLimit
    · rw [signed_small cap,if_neg (Nat.not_lt.mpr cap),
        show declared (b.val%128) tail = counts (b.val%128) (some n) rest by simp [declared,parsed,cap]]
      refine Parsed.prepend (t := put t 11 n) ((held hold).put (.inl rfl)) keep
        (Parsed.weaken (by omega : k ≤ j-35) ?_)
      exact drive_select _ remaining stack ((hold 22 (by decide) rfl).trans cut)
        ((hold 23 (by decide) rfl).trans sentinel) ((hold 24 (by decide) rfl).trans seven)
        (same.trans head) amount rfl cap
    have large := Nat.lt_of_not_ge (mt (signed_cap n).mp cap)
    rw [if_pos large, show declared (b.val%128) tail = none by simp [declared, parsed, cap]]
    exact Parsed.reject (by omega) ((held hold).put (.inl rfl)) keep

end RegScript.RVReserve
