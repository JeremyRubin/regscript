import RegScript.RV.Load.Count

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

private theorem limit_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 126 s =
      if s 12 ≥ s 17 then execute a code k 142 s else execute a code k 127 s := by rfl

private theorem choose (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 142 s =
      if s 15 = 0 then execute a code (k+1) 144 s
      else execute a code k 144 (put s 17 (a.plus 0 1)) := by rfl

private theorem check (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 144 s =
      if s 14 ≥ s 17 then execute a code k 147 s else execute a code k 145 s := by rfl

private theorem truncated (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 145 s = execute a code k 151 (put s 10 (a.plus 0 0)) := by rfl

private theorem accepted (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 147 s =
      let ptr := a.plus (s 10) (s 17)
      let avail := a.minus (s 14) (s 17)
      .write 8 (a.plus (s 11) 0) ptr <|
      .write 8 (a.plus (s 11) 8) avail <|
      execute a code k 151 (put (put s 12 ptr) 14 avail) := by rfl

private theorem finish (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 151 s =
      .write 8 (a.plus (s 13) 0) (s 10)
        (execute a code k 128 (put s 10 (a.ltU 0 (s 10)))) := by rfl

def payload (m : RAM) (input lit src left n : Nat) :=
  if n ≤ left then storeLE (consume m input src left n) 8 lit src
  else storeLE m 8 lit 0

private theorem take_payload {s : Registers} {src left n input lit : Nat} (k : Nat) (m : RAM)
    (ptr : s 10 = src) (reader : s 11 = input) (record : s 13 = lit)
    (available : s 14 = left) (need : s 17 = n)
    (nonnull : 0 < src) (endPtr : src+left < 2^64)
    (room : input+16 ≤ 2^64) (space : lit+16 ≤ 2^64) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+8) 144 s).drive m =
      (execute rv code j 128 t).drive (payload m input lit src left n) ∧
      t 10 = (if n ≤ left then 1 else 0) ∧ t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  rw [check rv s (k+7), available, need]
  have addr : rv.plus lit 0 = lit := Nat.mod_eq_of_lt (by omega)
  by_cases ok : n ≤ left
  · let t := put (put s 12 (src+n)) 14 (left-n)
    refine ⟨k, put t 10 1, Nat.le_refl _, ?_, by rw [if_pos ok]; rfl, rfl, ?_⟩
    · rw [if_pos ok, accepted rv s (k+3), ptr, reader, available, need,
        show rv.plus src n = src+n from Nat.mod_eq_of_lt (by omega),
        show rv.minus left n = left-n by change (left+2^64-n)%2^64 = _; omega,
        show rv.plus input 0 = input from Nat.mod_eq_of_lt (by omega),
        show rv.plus input 8 = input+8 from Nat.mod_eq_of_lt (by omega), Trace.drive, Trace.drive]
      change (execute rv code (k+3) 151 t).drive _ = _
      rw [finish, show t 13 = lit from record, show t 10 = src from ptr, addr,
        show rv.ltU 0 src = 1 from if_pos nonnull, Trace.drive, payload, if_pos ok, consume]
    · intro i hi
      unfold fixed at hi
      simp only [t, put, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 12 by omega),
        if_neg (show i ≠ 14 by omega)]
  · refine ⟨k+2, put (put s 10 0) 10 0, by omega, ?_, by rw [if_neg ok]; rfl, rfl, ?_⟩
    · rw [if_neg ok, truncated rv s (k+5), finish rv _ (k+2),
        show put s 10 (rv.plus 0 0) 13 = lit from record, addr, Trace.drive, payload, if_neg ok]
      rfl
    · intro i hi
      unfold fixed at hi
      simp only [put, if_neg (show i ≠ 10 by omega)]

private theorem selected {s : Registers} {kind count : Nat} (k : Nat)
    (mode : s 15 = kind) (size : s 17 = count) :
    ∃ j u, k ≤ j ∧ execute rv code (k+2) 142 s = execute rv code j 144 u ∧
      u 17 = (if kind = 0 then count else 1) ∧ ∀ i, i ≠ 17 → u i = s i := by
  rw [choose, mode]
  by_cases raw : kind = 0
  · rw [if_pos raw, if_pos raw]
    exact ⟨k+1, s, by omega, rfl, size, fun _ _ => rfl⟩
  · rw [if_neg raw, if_neg raw]
    exact ⟨k, put s 17 (rv.plus 0 1), Nat.le_refl _, rfl, rfl, fun _ h => if_neg h⟩

/-- If the regenerated count exceeds the output limit the pointer is
untouched. Otherwise take exactly one byte for a repeated run, even
when the count is zero. Failed takes store a null pointer. -/
theorem drive_payload {s : Registers} {src left count kind input lit limit : Nat}
    (k : Nat) (m : RAM) (ptr : s 10 = src) (reader : s 11 = input)
    (bound : s 12 = limit) (record : s 13 = lit) (available : s 14 = left)
    (mode : s 15 = kind) (size : s 17 = count)
    (nonnull : 0 < src) (endPtr : src+left < 2^64)
    (room : input+16 ≤ 2^64) (space : lit+16 ≤ 2^64) :
    let n := if kind = 0 then count else 1
    let after := if count ≤ limit then payload m input lit src left n else m
    ∃ j t, k ≤ j ∧ (execute rv code (k+11) 126 s).drive m =
      (execute rv code j 128 t).drive after ∧
      t 10 = (if count ≤ limit ∧ n ≤ left then 1 else 0) ∧
      t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  intro n after
  by_cases ok : count ≤ limit
  · obtain ⟨j, u, spare, step, need, same⟩ := selected (k+8) mode size
    obtain ⟨l, t, time, run, value, stack, stable⟩ :=
      take_payload (s := u) (n := n) (j-8) m ((same 10 (by decide)).trans ptr)
        ((same 11 (by decide)).trans reader) ((same 13 (by decide)).trans record)
        ((same 14 (by decide)).trans available) need nonnull endPtr room space
    rw [show j-8+8 = j by omega] at run
    refine ⟨l, t, by omega, ?_, ?_, stack.trans (same 2 (by decide)), ?_⟩
    · unfold after
      rw [limit_step rv s (k+10), bound, size, if_pos ok, step, if_pos ok]
      exact run
    · simpa only [ok, true_and] using value
    · exact fun i hi => (stable i hi).trans (same i (by unfold fixed at hi; omega))
  · refine ⟨k+9, put s 10 (rv.plus 0 0), by omega, ?_, ?_, rfl, ?_⟩
    · unfold after
      rw [limit_step rv s (k+10), bound, size, if_neg ok, reject_step rv s (k+9), if_neg ok]
    · rw [if_neg (fun h => ok h.1)]
      rfl
    intro i hi
    exact if_neg (by unfold fixed at hi; omega)

end RegScript.RVReadLiterals
