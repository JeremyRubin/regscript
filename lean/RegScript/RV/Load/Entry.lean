import RegScript.RV.Load.Image
import RegScript.RVSpills

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def code := loadLinked readLiteralsBytes 0

theorem code_length : code.length = 1078 := by decide +kernel

theorem entry (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+2) 0 r =
      .read 8 (a.plus (r 11) 8) fun n =>
        execute a code k (if n = 0 then 37 else 2) (put r 17 n) := by
  have step : execute a code (k+2) 0 r =
      .read 8 (a.plus (r 11) 8) fun n =>
        if n = 0 then execute a code k 37 (put r 17 n)
        else execute a code k 2 (put r 17 n) := by rfl
  rw [step]
  congr 1
  funext n
  split <;> rfl

private theorem reject (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+2) 37 r =
      dispatch code.length (jalrTarget (r 1) 0) (put r 10 (a.plus 0 0))
        (execute a code k) := by rfl

/-- The length check precedes stack allocation and every payload load. -/
theorem call_empty {r : Registers} (k : Nat) (ret : ReturnAddress code.length (r 1))
    (room : r 11+16 ≤ 2^64) :
    (linked readLiteralsBytes (k+4) r).reaches [.read 8 (r 11+8) 0] (Returned r 0) := by
  change (execute rv code (k+2+2) 0 r).reaches _ _
  rw [entry, show rv.plus (r 11) 8 = r 11+8 from Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, rfl, by decide, ?_⟩
  change (execute rv code (k+2) 37 (put r 17 0)).reaches [] _
  rw [reject]
  exact return_to_caller (s := put (put r 17 0) 10 (rv.plus 0 0)) ret
    ((Preserved.put_reg r 17 0 rfl).trans (.put_reg _ 10 _ rfl)) rfl _

end RegScript.RVReadLiterals
