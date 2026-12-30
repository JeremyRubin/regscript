import ExecReductionLoopIterate
import ExecReductionL1Fill

/-! Select a scalar or two-pointer loop and establish its initial
    accumulator and stopping address. Empty inputs exit before either
    pointer is dereferenced. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel p q : Nat} {k : Kind} {vector : Bool}
  {flags : UInt8} {xs ys : List UInt8}

private def setup (k : Kind) (vector : Bool) (w : Registers) :=
  checked k vector rv (selected k rv w)

private theorem setup_stable : Stable w (setup k vector w) := by
  intro i _ h12 _ _ _ _
  cases k <;> cases vector <;> simp [setup, checked, selected, wide, put, h12]

private theorem beginLoop (code : Control (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry k.mode) w m)
    (which : vector = decide (w 19 ≠ 0)) :
    if w 20 = 0 then
      ∃ t n, Stable w t ∧ t 12 = 0 ∧ Link.AtPC text domain s n (start+669) t m
    else ∃ n, Link.AtPC text domain s n (start+clearSite k vector) (setup k vector w) m := by
  have sel := code.select k rv w
  have pos : 0 < (if wide k then 2 else 1) := by split <;> decide
  have selectedPC : Link.AtPC text domain s (fuel + (if wide k then 2 else 1))
      (start+checkSite k vector) (selected k rv w) m := by
    by_cases zero : w 19 = 0
    · simp only [zero, ne_eq, not_true_eq_false, decide_false] at which
      rw [which]
      rw [if_pos zero] at sel
      exact hit.then_tail image pos sel
    rw [show vector = true from which.trans (decide_eq_true zero)]
    rw [if_neg zero] at sel
    exact hit.then_tail image pos sel
  have test := code.check k vector rv (selected k rv w)
  have len : selected k rv w 20 = w 20 := by cases k <;> rfl
  have count : 0 < (if vector ∨ wide k then 1 else 2) := by split <;> decide
  dsimp only at test
  rw [len] at test
  split
  · rename_i empty
    rw [if_pos empty] at test
    by_cases narrow : vector ∧ ¬ wide k
    · rw [if_pos narrow] at test
      have clear := (selectedPC.then_tail image count test).then_tail image
        (by decide) (code.empty rv _)
      refine ⟨_, _, ?_, rfl, clear⟩
      intro i a b c d e f
      exact (if_neg b).trans (setup_stable (k := k) (vector := vector) (w := w) i a b c d e f)
    rw [if_neg narrow] at test
    refine ⟨_, _, setup_stable (k := k) (vector := vector), ?_, selectedPC.then_tail image count test⟩
    cases k <;> cases vector <;> first | rfl | exact (narrow (by decide)).elim
  rename_i live
  rw [if_neg live] at test
  exact ⟨_, selectedPC.then_tail image count test⟩

theorem Loops.run (code : Loops (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry k.mode) w m)
    (active : Writer domain v w pc m) (flag : w 10 = flags.toNat)
    (first : w 18 = p) (second : w 19 = q) (size : w 20 = xs.length)
    (left : SourceOp.Borrow domain m p xs)
    (right : (∃ pivot : UInt8, q = 0 ∧ ys = List.replicate xs.length pivot ∧ w 11 = pivot.toNat) ∨
      (q ≠ 0 ∧ SourceOp.Borrow domain m q ys ∧ ys.length = xs.length))
    (small : xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step k.mode) 0) := by
  subst p q
  let b := decide (w 19 ≠ 0)
  have beginPC := beginLoop (vector := b) code.control image hit rfl
  by_cases empty : xs = []
  · subst xs
    rw [if_pos (show w 20 = 0 from size)] at beginPC
    obtain ⟨t, n, stable, zero, done⟩ := beginPC
    exact ⟨n, t, stable.writer active, (stable 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans flag, zero, done⟩
  have nz := List.length_pos_iff.mpr empty
  rw [if_neg (by omega)] at beginPC
  obtain ⟨_, next⟩ := beginPC
  let t := initial k b rv (setup k b w)
  have stable : ∀ i, i ≠ 11 → i ≠ 12 → i ≠ 20 → t i = w i := by
    intro i a c d
    unfold t
    cases k <;> cases b <;> simp [initial, setup, checked, selected, wide, put, a, c, d]
  have held : Writer domain v t pc m := by
    refine ⟨⟨active.stack, (stable 2 (by decide) (by decide) (by decide)).trans active.sp,
      ?_, active.stored⟩, (stable 8 (by decide) (by decide) (by decide)).trans active.machine,
      (stable 9 (by decide) (by decide) (by decide)).trans active.dest⟩
    intro i quiet sp outside
    simp [volatile] at quiet
    simp [slots] at outside
    rw [stable i (by omega) (by omega) (by omega)]
    exact active.fixed i (by simp [volatile]; omega) sp (by simp [slots]; omega)
  have sizeEq : ys.length = xs.length := by
    rcases right with ⟨_, _, eq, _⟩ | ⟨_, _, eq⟩
    · rw [eq, List.length_replicate]
    exact eq
  have rhs : Right domain m t b ys ∧ w (cursor b)+xs.length < 2^64 := by
    rcases right with ⟨pivot, zero, eq, reg⟩ | ⟨nz, src, _⟩
    · have scalar : b = false := by simp [b, zero]
      have same : t 11 = w 11 := by unfold t; rw [scalar]; cases k <;> rfl
      rw [scalar]
      exact ⟨⟨pivot, by rw [sizeEq]; exact eq, same.trans reg⟩, left.room⟩
    rw [show b = true from decide_eq_true nz]
    have same := stable 19 (by decide) (by decide) (by decide)
    exact ⟨show SourceOp.Borrow domain m (t 19) ys by rwa [same], by rw [← sizeEq]; exact src.room⟩
  have stop : t 20 = t (cursor b)+xs.length := by
    have a : setup k b w (cursor b) = w (cursor b) := by
      cases k <;> cases b <;> rfl
    have n : setup k b w 20 = w 20 := by apply setup_stable <;> decide
    change rv.plus (setup k b w (cursor b)) (setup k b w 20) = _
    rw [a, n, size, stable (cursor b) (by unfold cursor; split <;> decide)
      (by unfold cursor; split <;> decide) (by unfold cursor; split <;> decide)]
    exact Nat.mod_eq_of_lt rhs.2
  have zero : t (accReg k b) = 0 := by unfold t; cases k <;> cases b <;> rfl
  have pos : 0 < initSteps k b := by cases k <;> cases b <;> decide
  exact code.iterate image (next.then_tail image pos (code.control.init k b rv _)) held
    ((stable 10 (by decide) (by decide) (by decide)).trans flag)
    (by change SourceOp.Borrow domain m (t 18) xs; rw [stable 18 (by decide) (by decide) (by decide)]; exact left)
    rhs.1 stop empty sizeEq zero (i := 0) (Nat.zero_le _) (by omega)

theorem Code.run {mode : Mode} (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry mode) w m)
    (active : Writer domain v w pc m) (flag : w 10 = flags.toNat)
    (mapped : Mapped domain 1648 (base v)) (saved : readLE m 1 (base v+1559) = flags.toNat)
    (first : w 18 = p) (second : w 19 = q) (size : w 20 = xs.length)
    (left : SourceOp.Borrow domain m p xs) (apart : p+xs.length ≤ base v ∨ v 2 ≤ p)
    (right : (∃ pivot : UInt8, q = 0 ∧ ys = List.replicate xs.length pivot ∧ w 11 = pivot.toNat) ∨
      (q ≠ 0 ∧ SourceOp.Borrow domain m q ys ∧ ys.length = xs.length))
    (small : xs.length ≤ 520) :
    Link.ThroughMemory text domain (Result text domain v pc start m flags
      ((xs.zip ys).foldl (ReleaseReduction.step mode) 0)) s := by
  by_cases grouped : mode = .l1
  · subst mode
    exact code.l1.run image hit active mapped saved first second size left apart right small
  obtain ⟨kind, rfl⟩ : ∃ k : Kind, mode = k.mode := by
    cases mode
    · contradiction
    · exact ⟨.l0, rfl⟩
    · exact ⟨.l2sq, rfl⟩
    · exact ⟨.linf, rfl⟩
    · exact ⟨.dot, rfl⟩
    · exact ⟨.hamming, rfl⟩
  exact .done ⟨m, fun _ _ => rfl,
    code.loops.run image hit active flag first second size left right small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
