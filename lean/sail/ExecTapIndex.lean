import ExecTapBoundary
import ExecExtensionPool

/-! Check the unsigned bank selector against the live bank table before computing any row address. -/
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
  {id banks : Nat} {b : ReleaseDirectory.Bank}

theorem Input.put (h : Input domain v w pc m p xs id n) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ [20,21,22,23]) :
    Input domain v (RV64.put w i x) pc m p xs id n := by
  refine ⟨h.toFrame.put i x (ok.imp_right (by simp [slots]; omega)),?_,?_,h.node,h.bank,h.count⟩
  · have ne : 9 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.state
  have ne : 8 ≠ i := by rintro rfl; revert ok; decide
  exact (if_neg ne).trans h.dst

def Rejected (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (start : Nat) (v : Registers) (pc : Nat) (m : RAM) :=
  ∃ f q, Link.AtPC text domain s f (start+203) q m ∧ Frame domain v q pc m ∧ q 10 = 0

theorem Code.stop (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+202) w m)
    (frame : Frame domain v w pc m) : Rejected text domain s start v pc m :=
  ⟨_,_,hit.then_tail image (by decide) (code.reject rv w),frame.put 10 _ (by decide),rfl⟩

theorem Code.checkIndex (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+37) w m)
    (live : Input domain v w pc m p xs id n)
    (rows : Pool domain (v 10) pool banks m) :
    (banks ≤ id ∧ Rejected text domain s start v pc m) ∨
    (id < banks ∧ ∃ f t, Link.AtPC text domain s f (start+41) t m ∧
      Input domain v t pc m p xs id n ∧ t 10 = id ∧ t 22 = pool) := by
  obtain ⟨address,size,slot,count⟩ := rows.read
  let t := limitRegs rv w pool id banks
  have current : Input domain v t pc m p xs id n := by
    unfold t limitRegs
    iterate 3 refine Input.put ?_ _ _ (by decide)
    exact live
  have next : Link.AtPC text domain s (fuel+4)
      (if banks ≤ id then start+202 else start+41) t m := by
    apply hit.then_segment image (by decide)
    rw [code.limit,live.state,live.sp,address,live.stack.space.addr (by decide)]
    refine Link.Reaches.load rows.field rows.address ?_
    refine Link.Reaches.load (live.stack.space.slot (by decide)) live.bank ?_
    rw [size]
    refine Link.Reaches.load slot rows.size ?_
    rw [count]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at next
  · exact .inl ⟨by assumption,code.stop image next current.toFrame⟩
  exact .inr ⟨by omega,_,t,next,current,rfl,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
