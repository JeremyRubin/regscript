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
      Selected r m f p left acc seen k none ((execute rv code j 26 s).drive after)
  | zero {s : Registers} {after : RAM} {j : Nat} (fuel : k ≤ j)
      (active : Active r s f) (scratch : Scratch f m after) (clear : s 10 = 0) :
      Selected r m f p left acc seen k none ((execute rv code j 27 s).drive after)
  | accept {s : Registers} {after : RAM} {j : Nat} {i : Input} (fuel : k ≤ j)
      (loop : Loop r s f p left acc (seen || i.participates))
      (cost : s 11 = i.contribution) (small : i.contribution ≤ blockLimit+164)
      (scratch : Scratch f m after) :
      Selected r m f p left acc seen k (some i) ((execute rv code j 54 s).drive after)

theorem Selected.weaken {r : Registers} {m : RAM} {f p left acc j k : Nat} {seen answer run}
    (le : k ≤ j) (done : Selected r m f p left acc seen j answer run) :
    Selected r m f p left acc seen k answer run := by
  cases done with
  | accept ge l c sm sc => exact .accept (by omega) l c sm sc
  | reject ge a sc => exact .reject (by omega) a sc
  | zero ge a sc z => exact .zero (by omega) a sc z

theorem Loop.change {r s : Registers} {f p left acc d v : Nat} {seen : Bool}
    (loop : Loop r s f p left acc seen) (ok : d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 19) :
    Loop r (put s d v) f p left acc seen := by
  rcases ok with rfl | rfl | rfl | rfl
  all_goals
    exact ⟨loop.toActive.change (by unfold fixed; omega), loop.sum, loop.ptr, loop.block,
      loop.count, loop.ticks, loop.flag, loop.sentinel, loop.limit, loop.cut, loop.banks, loop.seven⟩

theorem Active.held {r s t : Registers} {f : Nat} (a : Active r s f) (hold : Held s t) :
    Active r t f :=
  ⟨(hold 2 (by decide) (by decide) rfl).trans a.sp, fun i hi hv =>
    (hold i (by unfold fixed at hi; omega) (by unfold fixed at hi; omega) hv).trans (a.keep i hi hv)⟩

theorem Loop.resume {r s t : Registers} {f p left acc : Nat} {seen flag : Bool}
    (loop : Loop r s f p left acc seen) (hold : Held s t) (value : t 10 = flag.toNat) :
    Loop r t f p left acc flag :=
  ⟨loop.toActive.held hold, (hold 20 (by decide) (by decide) rfl).trans loop.sum,
    fun more => (hold 21 (by decide) (by decide) rfl).trans (loop.ptr more),
    (hold 9 (by decide) (by decide) rfl).trans loop.block,
    (hold 18 (by decide) (by decide) rfl).trans loop.count,
    (hold 8 (by decide) (by decide) rfl).trans loop.ticks, value,
    (hold 23 (by decide) (by decide) rfl).trans loop.sentinel,
    (hold 25 (by decide) (by decide) rfl).trans loop.limit,
    (hold 26 (by decide) (by decide) rfl).trans loop.cut,
    (hold 22 (by decide) (by decide) rfl).trans loop.banks,
    (hold 24 (by decide) (by decide) rfl).trans loop.seven⟩

private theorem mark (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 89 s = execute a code k 54 (put s 10 (a.plus 0 1)) := by rfl

private theorem defaultCost (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 88 s = execute a code k 89 (put s 11 (a.plus (s 19) 164)) := by rfl

theorem allowance {physical : Nat} (bound : physical ≤ blockLimit) :
    rv.plus physical 164 = 164+physical :=
  (Nat.mod_eq_of_lt (by unfold blockLimit at bound;omega : physical+164 < 2^64)).trans (Nat.add_comm _ _)

/-- Reading a program commits participation even for an explicit zero.
Only the default path adds the physical witness allowance. -/
theorem drive_program {r s : Registers} {m : RAM} {f p left acc physical src : Nat}
    {wire : List Byte} {seen : Bool} (k : Nat)
    (layout : Layout r f) (loop : Loop r s f p left acc false)
    (size : s 19 = physical) (limit : physical ≤ blockLimit)
    (safe : src < 2^64) (ptr : s 11 = src) (length : s 12 = wire.length) (len : wire.length ≤ blockLimit)
    (backed : Backed m f src wire) :
    Selected r m f p left acc seen k ((amount wire).map (Input.register physical))
      ((execute rv code (k+121) 72 s).drive m) := by
  obtain ⟨j,t,after,ge,run,hold,keep,good⟩ :=
    drive_header (k+3) layout.room loop.sp ptr length safe (by unfold blockLimit at len;omega)
      backed loop.banks loop.sentinel loop.seven loop.limit
  rw [run]
  cases answer : amount wire with
  | none => exact .reject (by omega) (loop.toActive.held hold) keep
  | some v =>
    obtain ⟨value,cap⟩ := good _ answer
    have accept (u : Registers) (h : Held s u) (a : Nat) (le : k ≤ a)
        (cost : u 11 = v.getD (164+physical)) (small : v.getD (164+physical) ≤ blockLimit+164) :
        Selected r m f p left acc seen k (some (.register physical v))
          ((execute rv code (a+2) 89 u).drive after) := by
      rw [mark]
      exact .accept le (loop.resume (h.put (.inl rfl)) (by cases seen <;> rfl)) cost small keep
    rw [show j=j-3+2+1 by omega]
    cases v with
    | none =>
      change Selected _ _ _ _ _ _ _ _ _ ((execute rv code (j-3+2+1) 88 t).drive after)
      rw [defaultCost,(hold 19 (by decide) (by decide) rfl).trans size,allowance limit]
      exact accept _ (hold.put (.inl rfl)) (j-3) (by omega) rfl (by simp;omega)
    | some n => exact accept t hold (j-3+1) (by omega) value (by simp;have := cap n rfl;omega)

end RegScript.RVReserve
