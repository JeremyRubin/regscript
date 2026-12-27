import ExecReductionLoopBody

/-! Induct on the unread bytes. The two cursors advance together, but
  a null vector advances only an unused temporary. The running limit
  also bounds the signed comparison in the maximum loop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel p q acc i : Nat} {mode : Mode}
  {x y flags : UInt8} {xs ys : List UInt8}

def Right (domain : Nat → Prop) (m : RAM) (w : Registers) (ys : List UInt8) :=
  (∃ pivot : UInt8, w 11 = 0 ∧ ys = List.replicate ys.length pivot ∧ w 12 = pivot.toNat) ∨
  (w 11 ≠ 0 ∧ SourceOp.Borrow domain m (w 16) ys)

private theorem Right.first (r : Right domain m w (y::ys)) :
    (w 11 = 0 ∧ w 12 = y.toNat) ∨
      (w 11 ≠ 0 ∧ Mapped domain 1 (rv.plus (w 16) 0) ∧
        readLE m 1 (rv.plus (w 16) 0) = y.toNat) := by
  rcases r with ⟨pivot, zero, eq, reg⟩ | ⟨nz, borrow⟩
  · rw [List.length_cons, List.replicate_succ] at eq
    exact .inl ⟨zero, by rw [(List.cons.inj eq).1, reg]⟩
  exact .inr ⟨nz, firstByte borrow⟩

private theorem Right.tail (r : Right domain m w (y::ys)) (a : Applied mode w t acc) :
    Right domain m t ys := by
  have keep : t 11 = w 11 := a.stable 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases r with ⟨pivot, zero, eq, reg⟩ | ⟨nz, borrow⟩
  · rw [List.length_cons, List.replicate_succ] at eq
    exact .inl ⟨pivot, keep.trans zero, (List.cons.inj eq).2,
      (a.stable 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg⟩
  have := borrow.room
  rw [List.length_cons] at this
  refine .inr ⟨by rwa [keep], ?_⟩
  rw [a.right, show rv.plus (w 16) 1 = w 16+1 from Nat.mod_eq_of_lt (by omega)]
  exact borrow.tail

def Done (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (flags : UInt8) (total : Nat) :=
  ∃ n t, ByteCaller domain v t pc m ∧ t 10 = flags.toNat ∧ t 14 = total ∧
    Link.AtPC text domain s n (start+589) t m

theorem Code.iterate (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+head mode) w m)
    (active : ByteCaller domain v w pc m) (flag : w 10 = flags.toNat)
    (left : SourceOp.Borrow domain m (w 13) xs) (right : Right domain m w ys)
    (stop : w 15 = w 13+xs.length) (live : xs ≠ []) (size : ys.length = xs.length)
    (total : w (accumulator mode) = acc) (bound : acc ≤ limit i mode)
    (small : i+xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step mode) acc) := by
  induction xs generalizing w fuel acc i ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      rw [List.length_cons] at small stop
      have next : ReleaseReduction.step mode acc (x,y) ≤ limit (i+1) mode :=
        fold_bound mode [(x,y)] i acc bound
      have fits : ReleaseReduction.step mode acc (x,y) < 2^32 := by
        cases mode <;> simp only [limit] at next <;> omega
      obtain ⟨t, _, applied, back⟩ := code.pair image hit left right.first total fits
        (fun eq => by subst mode; exact bound)
      have room := left.room
      rw [List.length_cons] at room
      have inc : t 13 = w 13+1 := applied.left.trans (Nat.mod_eq_of_lt (by omega))
      have endPtr : t 15 = t 13+xs.length := by
        rw [applied.stable 15 (by decide) (by decide) (by decide) (by decide) (by decide)]
        omega
      have held := applied.stable.caller active
      have reg := (applied.stable 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans flag
      have branch := code.control.more mode t
      rw [List.zip_cons_cons, List.foldl_cons]
      by_cases empty : xs = []
      · subst xs
        rw [List.length_nil] at endPtr
        rw [if_pos (by omega)] at branch
        exact ⟨_, t, held, reg, applied.result, back.then_tail image (by decide) branch⟩
      have nz := List.length_pos_iff.mpr empty
      rw [if_neg (by omega)] at branch
      exact ih (back.then_tail image (by decide) branch) held reg (by rw [inc]; exact left.tail)
        (right.tail applied) endPtr empty size applied.next next (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
