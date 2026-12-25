import ExecReductionLoopArithmetic
import ExecReductionLoopDistance
import ExecReductionLoopMaximum

/-! The right operand comes from either the pivot register or the
  current vector byte. Both cases feed the same per-mode step. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 300000

open ReleaseReduction

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8} {mode : Mode}

private theorem Control.select (code : Control (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+head mode) w m)
    (rhs : (w 11 = 0 ∧ w 12 = y.toNat) ∨
      (w 11 ≠ 0 ∧ Mapped domain 1 (rv.plus (w 16) 0) ∧ readLE m 1 (rv.plus (w 16) 0) = y.toNat)) :
    ∃ n, Link.AtPC text domain s n (start+body mode) (put w (operand mode) y.toNat) m := by
  have test := code.pivot mode rv w
  dsimp only at test
  rcases rhs with ⟨zero, pivot⟩|⟨nonzero, mapped, read⟩
  · rw [if_pos zero, pivot, show rv.plus y.toNat 0 = y.toNat from Nat.mod_eq_of_lt
        (by have := y.toNat_lt; omega)] at test
    exact ⟨_, hit.then_tail image (by decide) test⟩
  rw [if_neg nonzero] at test
  have load := hit.then_tail image (by decide) test
  let t := put w (operand mode) (rv.plus (w 12) 0)
  have ptr : t 16 = w 16 := by cases mode <;> rfl
  have replace : put t (operand mode) y.toNat = put w (operand mode) y.toNat := by
    funext i
    by_cases h : i = operand mode <;> simp only [t, put, h, ↓reduceIte]
  refine ⟨fuel+2+fetch mode, ?_⟩
  apply load.then_segment image (by cases mode <;> decide)
  rw [code.vector]
  change Link.Reaches domain (.read 1 (rv.plus (t 16) 0) fun z =>
    .tail (address (start+body mode)) (put t (operand mode) z)) m _
  rw [ptr]
  refine Link.Reaches.load mapped read ?_
  rw [replace]
  exact Link.Reaches.tail _ _ _ _

private theorem Code.bodyStep (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+body mode) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs))
    (rhs : w (operand mode) = y.toNat)
    (total : w (accumulator mode) = acc)
    (bound : ReleaseReduction.step mode acc (x,y) < 2^32)
    (small : mode = .linf → acc ≤ 255) :
    Stepped text domain s start mode w m (ReleaseReduction.step mode acc (x,y)) := by
  cases mode with
  | l1 => exact (code.distance false).run image hit source rhs total bound
  | l2sq => exact (code.distance true).run image hit source rhs total bound
  | linf => exact code.maximum.run image hit source rhs total (small rfl)
  | l0 | dot | hamming => exact code.arithmetic.run image (by decide) hit source rhs total bound

theorem Code.pair (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+head mode) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs))
    (rhs : (w 11 = 0 ∧ w 12 = y.toNat) ∨
      (w 11 ≠ 0 ∧ Mapped domain 1 (rv.plus (w 16) 0) ∧ readLE m 1 (rv.plus (w 16) 0) = y.toNat))
    (total : w (accumulator mode) = acc)
    (bound : ReleaseReduction.step mode acc (x,y) < 2^32)
    (small : mode = .linf → acc ≤ 255) :
    Stepped text domain s start mode w m (ReleaseReduction.step mode acc (x,y)) := by
  obtain ⟨_, go⟩ := code.control.select image hit rhs
  let t := put w (operand mode) y.toNat
  have left : t 13 = w 13 := by cases mode <;> rfl
  have right : t 16 = w 16 := by cases mode <;> rfl
  have picked : t (operand mode) = y.toNat := if_pos rfl
  have before : t (accumulator mode) = acc := by cases mode <;> exact total
  rw [← left] at source
  obtain ⟨u, n, step, done⟩ := code.bodyStep image go source picked before bound small
  refine ⟨u, n, ⟨?_, step.left.trans (congrArg (rv.plus · 1) left),
      step.right.trans (congrArg (rv.plus · 1) right), step.result, step.next⟩, done⟩
  intro i h5 h13 h14 h16 h17
  apply (step.stable i h5 h13 h14 h16 h17).trans
  have ne : i ≠ operand mode := by unfold operand; split <;> assumption
  exact if_neg ne

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
