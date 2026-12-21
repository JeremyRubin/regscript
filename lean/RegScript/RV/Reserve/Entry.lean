import RegScript.RV.Reserve.Image
import RegScript.RVSpills
import RegScript.Admission

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def code := loadLinked reserveBytes 0

theorem words : code.length = 185 := by decide +kernel

def badArgs (r : Registers) : Prop :=
  r 10 = 0 ∨ r 13 = 0 ∨ (r 11 = 0 ∧ r 12 ≠ 0)

private theorem start (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+5) 0 r =
      let s := put r 14 (a.plus 0 0)
      if r 10 = 0 then execute a code (k+3) 10 s else
      if r 13 = 0 then execute a code (k+2) 10 s else
      if r 11 ≠ 0 then execute a code (k+1) 5 s else
      if r 12 ≠ 0 then execute a code k 9 s else execute a code k 5 s := by rfl

private theorem early (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+2) 10 r =
      dispatch code.length (jalrTarget (r 1) 0) (put r 10 (a.plus (r 14) 0))
        (execute a code k) := by rfl

private theorem zero (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+1) 9 r = execute a code k 10 (put r 14 (a.plus 0 0)) := by rfl

private theorem leave {r : Registers} (ret : ReturnAddress code.length (r 1)) (k : Nat) :
    (execute rv code (k+2) 10 (put r 14 0)).reaches [] (Returned r 0) := by
  rw [early]
  exact return_to_caller (s := put (put r 14 0) 10 0) ret
    ((Preserved.put_reg _ 14 _ rfl).trans (.put_reg _ 10 _ rfl)) rfl _

/-- Invalid pointers are rejected before the block balance is read.
A null input array is permitted for an empty transaction. -/
theorem call_null {r : Registers} (k : Nat) (ret : ReturnAddress code.length (r 1))
    (bad : badArgs r) :
    (linked reserveBytes (k+8) r).reaches [] (Returned r 0) := by
  change (execute rv code (k+3+5) 0 r).reaches _ _
  rw [start]
  dsimp only
  split
  · exact leave ret (k+4)
  split
  · exact leave ret (k+3)
  unfold badArgs at bad
  rw [if_neg (by omega : ¬r 11 ≠ 0), if_pos (by omega : r 12 ≠ 0),
    zero rv _ (k+2), put_same (show (put r 14 (rv.plus 0 0)) 14 = rv.plus 0 0 from rfl)]
  exact leave ret k

theorem signed_cap (n : Nat) : rv.signed 32 n ≤ blockLimit ↔ n ≤ blockLimit := by
  change sx 32 n ≤ 4000000 ↔ n ≤ 4000000
  unfold sx
  split <;> omega

theorem signed_small {n : Nat} (ok : n ≤ blockLimit) : rv.signed 32 n = n := by
  unfold blockLimit at ok
  exact if_pos (by omega : n < 2^(32-1))

private theorem balance_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 5 s =
      .read 4 (a.plus (s 10) 0) fun n =>
        let limit := a.plus 4001792 (2^64-1792)
        let t := put (put (put s 15 (a.signed 32 n)) 14 4001792) 14 limit
        if limit ≥ a.signed 32 n then execute a code k 12 t else execute a code k 9 t := by rfl

def checked (r : Registers) (n : Nat) :=
  put (put (put (put r 14 0) 15 (rv.signed 32 n)) 14 4001792) 14 blockLimit

theorem enter {r : Registers} {m : RAM} {n : Nat} (k : Nat)
    (valid : ¬badArgs r) (addr : r 10 < 2^64) (balance : readLE m 4 (r 10) = n) :
    ∃ j, k ≤ j ∧ (linked reserveBytes (k+9) r).drive m =
      (execute rv code j (if n ≤ blockLimit then 12 else 9) (checked r n)).drive m := by
  have init : ∃ j, k+4 ≤ j ∧ linked reserveBytes (k+9) r = execute rv code j 5 (put r 14 0) := by
    change ∃ j, _ ∧ execute rv code (k+4+5) 0 r = _
    unfold badArgs at valid
    rw [start]
    dsimp only
    rw [if_neg (by omega : ¬r 10 = 0), if_neg (by omega : ¬r 13 = 0)]
    split
    · exact ⟨k+5, by omega, rfl⟩
    · rw [if_neg (by omega : ¬r 12 ≠ 0)]
      exact ⟨k+4, by omega, rfl⟩
  obtain ⟨j, ge, eq⟩ := init
  refine ⟨j-4, by omega, ?_⟩
  rw [eq, show j = j-4+4 by omega, balance_step, show rv.plus (put r 14 0 10) 0 = r 10
    from Nat.mod_eq_of_lt addr, Trace.drive, balance]
  dsimp only
  rw [show rv.plus 4001792 (2^64-1792) = blockLimit from rfl,
    show j-4+4-4 = j-4 by omega]
  by_cases ok : n ≤ blockLimit
  · rw [if_pos ok, if_pos ((signed_cap n).mpr ok)]; rfl
  · rw [if_neg ok, if_neg (mt (signed_cap n).mp ok)]; rfl

theorem drive_over {r : Registers} {m : RAM} {n : Nat} (k : Nat)
    (ret : ReturnAddress code.length (r 1)) (valid : ¬badArgs r)
    (addr : r 10 < 2^64) (balance : readLE m 4 (r 10) = n) (over : ¬n ≤ blockLimit) :
    let run := (linked reserveBytes (k+12) r).drive m
    Returned r 0 run.1 ∧ run.2 = m := by
  obtain ⟨j, ge, eq⟩ := enter (k+3) valid addr balance
  rw [if_neg over] at eq
  have step := zero rv (checked r n) (j-3+2)
  rw [show j-3+2+1 = j by omega, early] at step
  have keep : Preserved r (put (put (checked r n) 14 0) 10 0) := by
    unfold checked
    repeat first | exact .refl _ | refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  dsimp only
  rw [eq, step]
  exact reaches_drive (return_to_caller ret keep rfl _) trivial

end RegScript.RVReserve
