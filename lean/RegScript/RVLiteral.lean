import RegScript.RVLinkedImages
import RegScript.RVSkip

namespace RegScript.RVReader
open RV64

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

private def literal := loadLinked skipLiteralBytes 0

private theorem takeAt : embedded (load rsTakeBytes 0) literal 9 = true := by decide +kernel

private def start (m : Alu) (s : Registers) (len pos : Nat) : Registers :=
  put (put (put s 12 len) 13 pos) 12 (m.minus len pos)

private def entry (m : Alu) (s : Registers) := put (put s 12 (m.plus 0 0)) 6 (address 7)

private theorem jump (m : Alu) (s : Registers) (k : Nat) :
    execute m literal (k+1) 8 (entry m s) = execute m literal k 9 (entry m s) := by
  have h : execute m literal (k+1) 8 (entry m s) =
      dispatch literal.length (jalrTarget (address 7) 8) (entry m s) (execute m literal k) := by rfl
  rw [h, show jalrTarget (address 7) 8 = address 9 from rfl]
  rfl

private theorem reject (m : Alu) (s : Registers) (k : Nat) :
    execute m literal (k+2) 4 s =
      dispatch literal.length (jalrTarget (s 1) 0) (put s 10 (m.plus 0 0))
        (execute m literal k) := by rfl

private theorem execute_literal (m : Alu) (s : Registers) (k : Nat) :
    execute m literal (k+4) 0 s =
      .read 8 (m.plus (s 10) 8) fun len =>
      .read 8 (m.plus (s 10) 16) fun pos =>
        let current := start m s len pos
        if m.minus len pos ≥ s 11 then
          execute m literal k 6 current else execute m literal k 4 current := by rfl

private theorem accept (m : Alu) (s : Registers) (k : Nat) :
    execute m literal (k+2) 6 s = execute m literal k 8 (entry m s) := by rfl

def literalEvents (r data pos n : Nat) (wire : Bytes) :=
  header r pos wire ++ if n ≤ wire.length then takeEvents r 0 data pos n wire else []

/-- The guard leaves an oversized literal untouched. A fitting one
tail-calls the linked reader, which returns directly through the
original ra. The callee reloads both length and cursor. -/
theorem call_literal (s : Registers) (r data pos n : Nat) (wire : Bytes)
    (ra : ReturnAddress 27 (s 1)) (reader : r + 24 ≤ 2^64) (count : n < 2^64)
    (length : pos + wire.length < 2^64) (ptr : data + pos < 2^64) :
    (linked skipLiteralBytes 17 (put (put s 10 r) 11 n)).reaches
      (literalEvents r data pos n wire)
      (Returned s (if (Wire.fixed n wire).isSome then 1 else 0)) := by
  let args := put (put s 10 r) 11 n
  change (execute rv literal 17 0 args).reaches _ _
  rw [execute_literal rv args 13, fixed_ok]
  refine ⟨rfl, Nat.mod_eq_of_lt (by change r+8 < 2^64; omega), length, rfl,
    Nat.mod_eq_of_lt (by change r+16 < 2^64; omega), by omega, ?_⟩
  have save : Preserved s (start rv args (pos+wire.length) pos) := by
    unfold start args
    repeat first | exact .refl _ | refine Preserved.trans ?_ (.put_reg _ _ _ (by decide))
  simp only [show rv.minus = sub from rfl, remaining _ _ length, show args 11 = n by rfl]
  by_cases h : n ≤ wire.length
  · simp only [h, if_true]
    let t := start rv args (pos + wire.length) pos
    have keep : Preserved s (entry rv t) :=
      save.trans ((Preserved.put_reg _ 12 0 rfl).trans (.put_reg _ 6 _ rfl))
    have read := skip (entry rv t) r data pos n wire reader count length ptr rfl rfl rfl
    rw [if_pos h] at read
    have done := compose (spare := 0) (rest := []) (finish := Returned s 1) takeAt read
      (fun _ _ _ safe res => return_to_caller ra (keep.trans safe) res _)
    rw [List.append_nil] at done
    rw [accept rv _ 11, jump rv _ 10]
    exact done
  · simp only [h, if_false]
    rw [reject rv _ 11, show literal.length = 27 from rfl, save 1 rfl,
      target_aligned ra.fits ra.aligned, dispatch,
      if_neg (fun h => h ra.aligned), if_neg ra.outside]
    exact ⟨rfl, rfl, save.trans (.put_reg _ 10 _ rfl)⟩

end RegScript.RVReader
