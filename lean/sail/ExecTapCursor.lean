import ExecTapRing

/-! The bank row, selector and requested depth stay live from budget debit through the last SHA iteration. The first node can be read directly from its selected source. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d : Ring) (depth : Nat) : Prop extends Frame domain v w pc m where
  state : w 9 = v 10
  dst : w 8 = v 12
  array : w 20 = d.row
  levels : w 21 = depth
  row : w 22 = d.row

theorem Active.put (h : Active domain v w pc m d depth) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ [1,18,19,23,24,25,26,27]) :
    Active domain v (RV64.put w i x) pc m d depth := by
  refine ⟨h.toFrame.put i x (ok.imp_right (by simp [slots]; omega)),?_,?_,?_,?_,?_⟩
  all_goals
    have ne (j : Nat) (fixed : j ∈ [8,9,20,21,22]) : j ≠ i := by
      rintro rfl
      simp [volatile] at ok fixed
      omega
    refine (if_neg (ne _ (by decide))).trans ?_
  exact h.state
  exact h.dst
  exact h.array
  exact h.levels
  exact h.row

theorem Active.keep (h : Active domain v w pc m d depth) (kept : Held w t)
    (same : Scratch (base v) a m) : Active domain v t pc a d depth := by
  have frame : Frame domain v t pc a := by
    refine ⟨h.stack,(kept 2 rfl (by decide) (by decide) (by decide) (by decide)).trans h.sp,
      ?_,?_⟩
    · intro i quiet ne outside
      have skip := outside
      simp only [slots,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
        or_false,not_or] at skip
      exact (kept i quiet skip.1 skip.2.2.2.1 skip.2.2.2.2.1
        (by simp [slots] at outside; omega)).trans (h.fixed i quiet ne outside)
    intro x mem
    have := slots.inside x mem
    exact (read_same _ _ (fun j lo hi => same j (by omega))).trans (h.stored x mem)
  refine ⟨frame,?_,?_,?_,?_,?_⟩
  all_goals refine (kept _ rfl (by decide) (by decide) (by decide) (by decide)).trans ?_
  exact h.state
  exact h.dst
  exact h.array
  exact h.levels
  exact h.row

theorem Active.clean (h : Active domain v w pc m d depth) : Clean w := by
  intro i far
  rw [h.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact h.stack.fits i

def visitPC (start : Nat) (first : Bool) := if first then start+74 else start+131

structure Node (domain : Nat → Prop) (sp : Nat) (m : RAM) (p : Nat) (xs : Bytes)
    : Prop extends Span domain sp m p xs where
  ptr : readLE m 8 (sp+152) = p
  width : readLE m 8 (sp+160) = 32

structure Visit (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d : Ring) (depth idx n p : Nat) (xs : Bytes) (first : Bool) : Prop
    extends Active domain v w pc m d depth where
  index : w 23 = idx
  left : (if first then depth else w 25) = n
  node : Node domain (base v) m p xs
  iter : first = false →
    p = base v+33 ∧ w 18 = 0x1b9a4 ∧ w 24 = base v+16 ∧ w 26 = base v+33 ∧ w 27 = 32

structure Comparing (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d : Ring) (depth idx n p start : Nat) (xs ys : Bytes) (first : Bool) : Prop
    extends Active domain v w pc m d depth where
  index : w 23 = idx
  left : (if first then depth else w 25) = n
  call : PairCall domain (base v) m w start p (d.ptr idx) xs ys first
  iter : first = false → w 18 = 0x1b9a4 ∧ w 26 = base v+33 ∧ w 27 = 32

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
