import RegScript.RV.Reserve.Amount

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem status (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 76 s =
      if s 10 = 0 then execute a code k 101 s else execute a code k 77 s := by rfl

private theorem charge (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 77 s =
      .read 4 (a.plus (s 2) 32) fun n =>
        let t := put s 11 (a.signed 32 n)
        if a.signed 32 n ≥ s 20 then execute a code k 101 t else execute a code k 79 t := by rfl

theorem drive_declared {m : RAM} {f src pos : Nat} {tail : List Byte} {s : Registers} (k : Nat)
    (reader : Reader m f src pos tail) (sp : s 2 = f) (limit : s 20 = blockLimit+1) :
    Parsed s m f k (declared tail) ((execute rv code (k+64) 72 s).drive m) := by
  obtain ⟨j, t, after, fuel, step, hold, keep, ret, fields⟩ := drive_uleb (k+6) reader sp
  rw [step, show j = (j-6)+3+2+1 by omega, status, ret]
  cases parsed : Header.readU32 tail with
  | none =>
    rw [show declared tail = none by simp [declared, parsed], if_pos (by rfl)]
    exact Parsed.reject (by omega) hold keep
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    obtain ⟨amount, size, left⟩ := fields _ _ parsed
    have room := reader.room
    rw [if_neg (by simp), charge, (hold 2 (by decide) rfl).trans sp,
      (hold 20 (by decide) rfl).trans limit,
      show rv.plus f 32 = f+32 from Nat.mod_eq_of_lt (by omega), Trace.drive, amount]
    dsimp only
    by_cases cap : n ≤ blockLimit
    · rw [signed_small cap, if_neg (by omega : ¬n ≥ blockLimit+1)]
      have answer : declared tail = if rest.isEmpty then none else some (some n) := by
        simp [declared, parsed, cap]
      rw [answer]
      let u := put t 11 n
      refine Parsed.prepend (t := u) (stable hold rfl) keep ?_
      obtain ⟨a, b, c, ge, run, done⟩ := drive_remaining (s := u) (v := some n) (j-6)
        room ((hold 2 (by decide) rfl).trans sp) size left rfl
        (fun y h => by rw [← Option.some.inj h]; exact cap)
      exact ⟨a, b, c, by omega, run, done⟩
    have large : rv.signed 32 n ≥ blockLimit+1 := by have := signed_cap n; omega
    rw [if_pos large, show declared tail = none by simp [declared, parsed, cap]]
    exact Parsed.reject (by omega) (stable hold rfl) keep

end RegScript.RVReserve
