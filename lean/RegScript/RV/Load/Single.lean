import RegScript.RV.Load.Tree
import RegScript.RV.Load.Start

namespace RegScript.RVReadLiterals
open RV64 Zstd
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

/-- A nonzero prior log bypasses tree construction. The only register
overwritten before stream setup is the frame pointer argument. -/
theorem drive_prior {s : Registers} {m : RAM} {header log : Nat} (k : Nat)
    (frame : s 10 = header) (room : header+12 ≤ 2^64)
    (stored : readLE m 4 (header+8) = log) (live : 0 < log) (small : log < 2^31) :
    (execute rv code (k+2) 154 s).drive m =
      (execute rv code k 156 (put s 10 log)).drive m := by
  have signed : rv.signed 32 log = log := if_pos small
  rw [prior_step, frame, show rv.plus header 8 = header+8 from Nat.mod_eq_of_lt (by omega),
    Trace.drive, stored]
  dsimp only
  rw [signed, if_neg (Nat.ne_of_gt live)]

theorem select_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 156 s =
      .write 4 (a.plus (s 13) 80) (a.low 0)
        (if s 8 = 0 then execute a code k 186 s else execute a code k 158 s) := by rfl

private theorem segment_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 186 s =
      .read 4 (a.plus (s 13) 12) fun n =>
        let count := a.signed 32 n
        .write 4 (a.plus (s 13) 84) (a.low count) <|
        .write 4 (a.plus (s 13) 88) (a.low count)
          (execute a code k 189 (put s 10 count)) := by rfl

def segmentMemory (m : RAM) (lit count : Nat) :=
  storeLE (storeLE (storeLE m 4 (lit+80) 0) 4 (lit+84) count) 4 (lit+88) count

def singleMemory (m : RAM) (lit src count : Nat) (input : ByteArray) :=
  startMemory (segmentMemory m lit count) lit src (startBits input)

theorem segment_outside {m : RAM} {lit count p : Nat} (away : p < lit+80 ∨ lit+92 ≤ p) :
    segmentMemory m lit count p = m p := by
  unfold segmentMemory
  repeat' rw [store_outside _ _ _ _ _ (by omega)]

theorem single_outside {m : RAM} {lit src count p : Nat} {input : ByteArray}
    (away : p < lit+16 ∨ lit+92 ≤ p) : singleMemory m lit src count input p = m p := by
  unfold singleMemory
  cases startBits input with
  | none => exact segment_outside (by omega)
  | some bits =>
    rw [startMemory, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact segment_outside (by omega)

/-- Format zero uses the entire regenerated count as the only segment.
The stream fields are written even when the reverse marker is invalid. -/
theorem drive_single {s : Registers} {m : RAM} {lit src count : Nat} (k : Nat) (input : ByteArray)
    (format : s 8 = 0) (record : s 13 = lit) (source : s 14 = src) (length : s 20 = input.size)
    (stored : readLE m 4 (lit+12) = count) (short : count < 2^31)
    (room : lit+92 ≤ 2^64) (fits : src+input.size ≤ 2^64) (small : input.size ≤ 4000000)
    (separate : src+input.size ≤ lit ∨ lit+92 ≤ src) (data : PlainAt m src input 0 input.size) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+47) 156 s).drive m =
      (execute rv code j 128 t).drive (singleMemory m lit src count input) ∧
      t 10 = (if (startBits input).isSome then 1 else 0) ∧
      t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  have field : readLE (storeLE m 4 (lit+80) 0) 4 (lit+12) = count :=
    (read_other _ _ _ _ _ _ (by omega)).trans stored
  have signed : rv.signed 32 count = count := if_pos short
  have init : (execute rv code (k+47) 156 s).drive m =
      (execute rv code (k+42) 189 (put s 10 count)).drive (segmentMemory m lit count) := by
    rw [select_step rv s (k+45), format, if_pos rfl, record,
      show rv.plus lit 80 = lit+80 from Nat.mod_eq_of_lt (by omega),
      show rv.low 0 = 0 from rfl, Trace.drive, segment_step rv s (k+42), record,
      show rv.plus lit 12 = lit+12 from Nat.mod_eq_of_lt (by omega),
      show rv.plus lit 84 = lit+84 from Nat.mod_eq_of_lt (by omega),
      show rv.plus lit 88 = lit+88 from Nat.mod_eq_of_lt (by omega),
      Trace.drive, field]
    dsimp only
    rw [signed, show rv.low count = count from Nat.mod_eq_of_lt (by omega : count < 2^32),
      Trace.drive, Trace.drive, segmentMemory]
  have backed : PlainAt (segmentMemory m lit count) src input 0 input.size := by
    refine ⟨data.1, ?_⟩
    intro i hi
    rw [segment_outside (by omega)]
    exact data.2 i hi
  obtain ⟨j, t, budget, step, value, stack, same⟩ :=
    drive_start (s := put s 10 count) k input record source length room fits small separate backed
  refine ⟨j, t, budget, init.trans step, value, stack, ?_⟩
  intro i hi
  exact (same i hi).trans (if_neg (by unfold fixed at hi; omega))

end RegScript.RVReadLiterals
