import ExecReductionLoopArithmetic
import ExecReductionLoopMaximum

/-! The right input is either a fixed pivot or an equally long span.
    Both forms leave the flags available for serialization. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel acc i : Nat} {k : Kind} {vector : Bool}
  {x y flags : UInt8} {xs ys : List UInt8}

def Right (domain : Nat → Prop) (m : RAM) (w : Registers) (vector : Bool) (ys : List UInt8) :=
  if vector then SourceOp.Borrow domain m (w 19) ys
  else ∃ pivot : UInt8, ys = List.replicate ys.length pivot ∧ w 11 = pivot.toNat

theorem Right.first (r : Right domain m w vector (y::ys)) : Operand domain m w vector y := by
  unfold Right at r
  unfold Operand
  split at r
  · rename_i vec
    rw [if_pos vec]
    exact firstByte r
  rename_i scalar
  rw [if_neg scalar]
  obtain ⟨pivot, eq, reg⟩ := r
  rw [List.length_cons, List.replicate_succ] at eq
  rw [(List.cons.inj eq).1, reg]

theorem Right.tail (r : Right domain m w vector (y::ys)) (a : Applied k vector w t acc) :
    Right domain m t vector ys := by
  have right := a.right
  unfold Right at *
  cases vector <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  · obtain ⟨pivot, eq, reg⟩ := r
    rw [List.length_cons, List.replicate_succ] at eq
    exact ⟨pivot, (List.cons.inj eq).2, right.trans reg⟩
  have := r.room
  rw [List.length_cons] at this
  rw [right, show rv.plus (w 19) 1 = w 19+1 from Nat.mod_eq_of_lt (by omega)]
  exact r.tail

theorem Loops.pair (code : Loops (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+head k vector) w m)
    (left : SourceOp.Borrow domain m (w 18) (x::xs)) (right : Operand domain m w vector y)
    (total : w (accReg k vector) = acc) (bound : acc ≤ limit i k.mode) (small : i < 520) :
    Stepped text domain s start k vector w m (ReleaseReduction.step k.mode acc (x,y)) := by
  by_cases maximum : k = .linf
  · subst k
    exact code.maximum.run image hit left right total bound
  have next : ReleaseReduction.step k.mode acc (x,y) ≤ limit (i+1) k.mode :=
    fold_bound k.mode [(x,y)] i acc bound
  exact code.arithmetic.run image maximum hit left right total
    (by cases k <;> simp only [Kind.mode, limit] at next ⊢ <;> omega)

def Done (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (flags : UInt8) (total : Nat) :=
  ∃ n t, Writer domain v t pc m ∧ t 10 = flags.toNat ∧ t 12 = total ∧
    Link.AtPC text domain s n (start+669) t m

theorem Control.result (code : Control (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+exitSite k vector) w m)
    (active : Writer domain v w pc m) (flag : w 10 = flags.toNat)
    (total : w (accReg k vector) = acc) (bound : acc ≤ limit i k.mode) (small : i ≤ 520) :
    Done text domain s v pc start m flags acc := by
  have pos : 0 < exitSteps k vector := by cases k <;> cases vector <;> decide
  have stable : Stable w (finished k vector rv w) := by
    intro j h11 h12 _ _ _ _
    cases k <;> cases vector <;> simp [finished, wide, accReg, put, h11, h12]
  refine ⟨_, _, stable.writer active, ?_, ?_, hit.then_tail image pos (code.finish k vector rv w)⟩
  · exact (stable 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans flag
  have low (n : Nat) (h : n ≤ 520*8) : rv.right (rv.left n 48) 48 = n := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have byte (n : Nat) (h : n ≤ 255) : rv.mask n 255 = n :=
    (Nat.and_two_pow_sub_one_eq_mod n 8).trans (Nat.mod_eq_of_lt (by omega))
  rw [← total]
  cases k <;> cases vector <;> simp only [Kind.mode, limit] at bound <;>
    first | rfl | exact byte _ (by omega) | exact low _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
