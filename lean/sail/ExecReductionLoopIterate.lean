import ExecReductionLoopBody

/-! Induct on the remaining bytes. The linked comparison uses the
    right cursor on the vector path and the left cursor otherwise.
    The maximum loops reverse the sense of that branch. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel acc i : Nat} {k : Kind} {vector : Bool}
  {x y flags : UInt8} {xs ys : List UInt8}

private theorem cursorStep (a : Applied k vector w t acc)
    (left : SourceOp.Borrow domain m (w 18) (x::xs))
    (right : Right domain m w vector (y::ys)) :
    t 18 = w 18+1 ∧ t (cursor vector) = w (cursor vector)+1 := by
  have := left.room
  rw [List.length_cons] at this
  have inc : t 18 = w 18+1 := a.left.trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨inc, ?_⟩
  cases vector
  · exact inc
  have r : SourceOp.Borrow domain m (w 19) (y::ys) := right
  have := r.room
  rw [List.length_cons] at this
  have step : t 19 = rv.plus (w 19) 1 := a.right
  exact step.trans (Nat.mod_eq_of_lt (by omega))

theorem Loops.iterate (code : Loops (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+head k vector) w m)
    (active : Writer domain v w pc m) (flag : w 10 = flags.toNat)
    (left : SourceOp.Borrow domain m (w 18) xs) (right : Right domain m w vector ys)
    (stop : w 20 = w (cursor vector)+xs.length) (live : xs ≠ []) (size : ys.length = xs.length)
    (total : w (accReg k vector) = acc) (bound : acc ≤ limit i k.mode)
    (small : i+xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step k.mode) acc) := by
  induction xs generalizing w fuel acc i ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      rw [List.length_cons] at small stop
      have next : ReleaseReduction.step k.mode acc (x,y) ≤ limit (i+1) k.mode :=
        fold_bound k.mode [(x,y)] i acc bound
      obtain ⟨t, _, applied, back⟩ := code.pair image hit left right.first total bound (by omega)
      obtain ⟨inc, step⟩ := cursorStep applied left right
      have endPtr : t 20 = t (cursor vector)+xs.length := by
        rw [applied.stable 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        omega
      have held := applied.stable.writer active
      have reg := (applied.stable 10 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans flag
      have test := code.control.more k vector t
      rw [List.zip_cons_cons, List.foldl_cons]
      by_cases empty : xs = []
      · subst xs
        rw [List.length_nil, Nat.add_zero] at endPtr
        simp only [endPtr, ne_eq, not_true_eq_false, ↓reduceIte, ite_self] at test
        exact code.control.result image (back.then_tail image (by decide) test)
          held reg applied.result next (by omega)
      have nz := List.length_pos_iff.mpr empty
      have diff : t (cursor vector) ≠ t 20 := by omega
      simp only [if_neg diff, if_pos diff, ite_self] at test
      exact ih (back.then_tail image (by decide) test) held reg (by rw [inc]; exact left.tail)
        (right.tail applied) endPtr empty size applied.result next (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
