import ExecTapAdvance

/-! After the first level, the same SHA continuation is reused from s2 and the remaining depth in s9 controls the back edge. -/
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

theorem Code.moreNext (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+166) t a)
    (live : Comparing domain v w pc m d depth idx (n+1) p start xs ys false)
    (row : Table domain (base v) m (v 10) d)
    (inside : idx < d.cap) (short : n < 128)
    (out : Parent domain (base v) m a w t false xs ys) :
    Link.AtPC text domain s (fuel+1+10) (afterPC start n) (advanceRegs rv t d.cap)
      (commit a (base v)) ∧
      Stored domain v (advanceRegs rv t d.cap) pc (commit a (base v)) d depth
        (successor idx d.cap) n (TapPath.parent xs ys) := by
  have active := live.toActive.keep out.kept out.scratch
  have table := (out.kept 24 rfl (by decide) (by decide) (by decide) (by decide)).trans live.call.table
  have index := (out.kept 23 rfl (by decide) (by decide) (by decide) (by decide)).trans live.index
  have dst := (out.kept 26 rfl (by decide) (by decide) (by decide) (by decide)).trans
    (live.iter rfl).2.1
  have width := (out.kept 27 rfl (by decide) (by decide) (by decide) (by decide)).trans
    (live.iter rfl).2.2
  have left : t 25 = n+1 := out.dest.trans live.left
  have count : rv.addWord (t 25) (2^64-1) = n := by
    rw [left]
    simp only [rv,addw,sx]
    split <;> omega
  have space := active.stack.space
  have rowEq := row.keep out.scratch
  have := row.rowFits
  have good : Link.AtPC text domain s (fuel+1) (start+167) t a := by
    apply hit.then_segment image (by decide)
    rw [code.result,out.size,width,if_neg (by decide)]
    exact Link.Reaches.tail _ _ _ _
  have fields (op : Alu) (r : Registers) (n : Nat) :
      let q := advanceRegs op r n
      q 18 = r 18 ∧ q 24 = r 24 ∧ q 25 = op.addWord (r 25) (2^64-1) ∧
        q 26 = r 26 ∧ q 27 = r 27 := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a',b,c,d',e⟩ := fields rv t d.cap
  refine ⟨?_,?_,nextIndex index inside row.small,commit.node space out.result,
    fun _ => ⟨a'.trans out.seed,b.trans table,c.trans count,d'.trans dst,e.trans width⟩⟩
  · apply good.then_segment image (by decide)
    have cap : rv.plus d.row 4 = d.row+4 := Nat.mod_eq_of_lt (by omega)
    rw [code.advance,active.row,cap,active.sp,dst,width]
    simp (disch := decide) only [space.addr]
    refine Link.Reaches.load (fun j lo hi => row.rowSpan j (by omega) (by omega)) rowEq.capacity ?_
    iterate 2 refine Link.Reaches.store rfl ?_
    rw [count,afterPC]
    by_cases last : n = 0
    · rw [if_pos last,if_neg (by omega)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg last,if_pos last]
    exact Link.Reaches.tail _ _ _ _
  unfold advanceRegs
  iterate 7 refine Active.put ?_ _ _ (by decide)
  exact active.keep (Held.refl _) commit.keep

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
