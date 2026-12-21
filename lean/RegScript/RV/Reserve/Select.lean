import RegScript.RV.Reserve.Model

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Either reject this record or enter the accumulation step with
the contribution of the resolved input in a1. -/
inductive Selected (r : Registers) (m : RAM) (f p left acc : Nat) (seen : Bool) (k : Nat) :
    Option Input → Trace × RAM → Prop where
  | reject {s : Registers} {after : RAM} {j : Nat} (fuel : k ≤ j)
      (active : Active r s f) (scratch : Scratch f m after) :
      Selected r m f p left acc seen k none ((execute rv code j 101 s).drive after)
  | accept {s : Registers} {after : RAM} {j : Nat} {i : Input} (fuel : k ≤ j)
      (loop : Loop r s f p left acc (seen || i.participates))
      (cost : s 11 = i.contribution) (small : i.contribution ≤ blockLimit+164)
      (scratch : Scratch f m after) :
      Selected r m f p left acc seen k (some i) ((execute rv code j 34 s).drive after)

theorem Selected.weaken {r : Registers} {m : RAM} {f p left acc j k : Nat} {seen answer run}
    (le : k ≤ j) (done : Selected r m f p left acc seen j answer run) :
    Selected r m f p left acc seen k answer run := by
  cases done with
  | accept ge l c sm sc => exact .accept (by omega) l c sm sc
  | reject ge a sc => exact .reject (by omega) a sc

theorem Loop.change {r s : Registers} {f p left acc d v : Nat} {seen : Bool}
    (loop : Loop r s f p left acc seen) (ok : d = 11 ∨ d = 15 ∨ d = 22) :
    Loop r (put s d v) f p left acc seen := by
  rcases ok with rfl | rfl | rfl
  all_goals
    exact ⟨loop.toActive.change (by unfold fixed; omega), loop.sum, loop.ptr, loop.block,
      loop.count, loop.ticks, loop.flag, loop.sentinel, loop.limit, loop.cut, loop.banks⟩

private theorem select_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 86 s =
      if s 11 ≠ s 18 then execute a code (k+2) 34 s
      else execute a code k 34 (put s 11 (a.plus (s 22) 164)) := by rfl

theorem drive_select {r s : Registers} {m after : RAM} {f p left acc physical : Nat}
    {seen : Bool} {i : Input} {v : Option Nat} (k : Nat)
    (loop : Loop r s f p left acc (seen || i.participates)) (scratch : Scratch f m after)
    (size : s 22 = physical) (limit : physical ≤ blockLimit)
    (value : s 11 = raw v) (cap : ∀ n, v = some n → n ≤ blockLimit)
    (cost : i.contribution = v.getD (164+physical)) :
    Selected r m f p left acc seen k (some i) ((execute rv code (k+3) 86 s).drive after) := by
  unfold blockLimit at limit
  rw [select_step, loop.sentinel, value, size]
  cases v with
  | none =>
    rw [if_neg (fun h => h rfl)]
    have plus : rv.plus physical 164 = 164+physical :=
      (Nat.mod_eq_of_lt (by omega : physical+164 < 2^64)).trans (Nat.add_comm _ _)
    rw [plus]
    refine .accept (Nat.le_refl _) (loop.change (by decide)) cost.symm ?_ scratch
    rw [cost]
    change 164+physical ≤ 4000000+164
    omega
  | some n =>
    have bound := cap n rfl
    unfold blockLimit at bound
    rw [if_pos (by change n ≠ 2^64-1; omega)]
    refine .accept (by omega) loop (value.trans cost.symm) ?_ scratch
    rw [cost]
    change n ≤ 4000000+164
    omega

private def resumed (a : Alu) (s : Registers) :=
  put (put (put (put s 13 (a.plus (s 25) 0)) 10 (a.plus (s 24) 0)) 12
    (a.plus (s 23) 0)) 14 (a.plus 0 1)

private theorem resume_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 82 s = execute a code k 86 (resumed a s) := by rfl

/-- A program marks the transaction as participating, including when
its declared contribution is zero. Both reader calls can clobber all
caller-saved registers. -/
theorem drive_program {r s : Registers} {m after : RAM} {f p left acc physical src : Nat}
    {wire : List Byte} {seen : Bool} (k : Nat)
    (layout : Layout r f) (loop : Loop r s f p left acc seen) (count : left < 2^64)
    (scratch : Scratch f m after) (size : s 22 = physical) (limit : physical ≤ blockLimit)
    (safe : src < 2^64) (ptr : s 11 = src) (len : wire.length ≤ blockLimit)
    (backed : Backed after f src wire) :
    Selected r m f p left acc seen k ((amount wire).map (Input.register physical))
      ((execute rv code (k+100) 53 (put s 14 wire.length)).drive after) := by
  let u := put s 14 wire.length
  have fits (i : Nat) (hi : i = 10 ∨ i = 12 ∨ i = 13) : u i < 2^64 := by
    rcases hi with rfl | rfl | rfl
    · change s 10 < 2^64; exact loop.block.symm ▸ layout.fits 10
    · change s 12 < 2^64; exact loop.count.symm ▸ count
    · change s 13 < 2^64; exact loop.ticks.symm ▸ layout.fits 13
  obtain ⟨j, t, final, fuel, run, hold, keep, good⟩ :=
    drive_header (s := u) (wire := wire) (k+7) layout.room loop.sp ptr rfl fits safe
      (by unfold blockLimit at len; omega) backed loop.cut loop.banks
  have active : Active r t f := by
    apply Active.call _ hold
    unfold savedArgs u
    repeat first | exact loop.toActive | refine Active.change ?_ (by unfold fixed; omega)
  change Selected _ _ _ _ _ _ _ _ _ ((execute rv code (k+7+93) 53 u).drive after)
  rw [run]
  cases answer : amount wire with
  | none => exact .reject (by omega) active (scratch.trans keep)
  | some v =>
    obtain ⟨value, cap⟩ := good _ answer
    change Selected _ _ _ _ _ _ _ _ (some (.register physical v)) ((execute rv code j 82 t).drive final)
    rw [show j = j-7+3+4 by omega, resume_step]
    let z := resumed rv t
    have state : Loop r z f p left acc (seen || (Input.register physical v).participates) := by
      refine ⟨?_, (hold 8 (by decide) rfl).trans loop.sum,
        fun more => (hold 9 (by decide) rfl).trans (loop.ptr more), ?_, ?_, ?_, by cases seen <;> rfl,
        (hold 18 (by decide) rfl).trans loop.sentinel, (hold 19 (by decide) rfl).trans loop.limit,
        (hold 20 (by decide) rfl).trans loop.cut, (hold 21 (by decide) rfl).trans loop.banks⟩
      · unfold z resumed
        repeat first | exact active | refine Active.change ?_ (by unfold fixed; omega)
      · change rv.plus (t 24) 0 = r 10
        rw [(hold 24 (by decide) rfl).trans loop.block]
        exact Nat.mod_eq_of_lt (layout.fits _)
      · change rv.plus (t 23) 0 = left
        rw [(hold 23 (by decide) rfl).trans loop.count]
        exact Nat.mod_eq_of_lt count
      · change rv.plus (t 25) 0 = r 13
        rw [(hold 25 (by decide) rfl).trans loop.ticks]
        exact Nat.mod_eq_of_lt (layout.fits _)
    have selected := drive_select (j-7) state (scratch.trans keep)
      ((hold 22 (by decide) rfl).trans size) limit value cap rfl
    exact Selected.weaken (by omega) selected

end RegScript.RVReserve
