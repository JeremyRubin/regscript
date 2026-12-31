import ExecTapDebit
import ExecTapFold

/-! A depth-zero operation passes the original source to the writer without invoking the hash. All other paths use the last returned digest. -/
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

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

structure Final (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d : Ring) (count depth idx p : Nat) (xs : Bytes) : Prop
    extends Active domain v w pc m d depth where
  index : w 23 = idx
  live : w 10 = count
  consumed : w 11 = depth
  remain : w 13 = count-depth
  value : w 12 = p
  node : Node domain (base v) m p xs

private theorem sext (small : n ≤ 520000) :
    rv.signed 32 n = n ∧ rv.addWord n 0 = n := by
  simp only [rv,addw,sx]
  split <;> split <;> omega

private theorem sub (small : count ≤ 520000) (enough : depth ≤ count) :
    rv.subWord count depth = count-depth := by
  simp only [rv,subw,sx]
  split <;> omega

theorem Code.zero (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+96) w m)
    (live : Active domain v w pc m d 0)
    (index : w 23 = idx) (avail : w 10 = count) (small : count ≤ 520000)
    (node : Node domain (base v) m p xs) :
    ∃ t, Link.AtPC text domain s (fuel+2+3) (start+182) t m ∧
      Final domain v t pc m d count 0 idx p xs := by
  let r := identityRegs w p
  have load : Link.AtPC text domain s (fuel+2) (start+179) r m := by
    apply hit.then_segment image (by decide)
    rw [code.identity,live.sp,live.stack.space.addr (by decide)]
    exact Link.Reaches.load (live.stack.space.slot (by decide)) node.ptr (.tail _ _ _ _)
  let t := finishZeroRegs rv r
  have current : Active domain v t pc m d 0 := by
    unfold t r finishZeroRegs identityRegs
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact live
  have fields (op : Alu) (q : Registers) :
      let next := finishZeroRegs op q
      next 10 = op.addWord (q 10) 0 ∧ next 11 = op.addWord (q 21) 0 ∧
      next 13 = op.subWord (q 10) (q 21) := ⟨rfl,rfl,rfl⟩
  obtain ⟨before,depth,left⟩ := fields rv r
  have a : r 10 = count := avail
  have b : r 21 = 0 := live.levels
  rw [a,(sext small).2] at before
  rw [b] at depth
  rw [a,b,sub small (Nat.zero_le _)] at left
  exact ⟨t,load.then_tail image (by decide) (code.finishZero rv r),
    current,index,before,depth,left,rfl,node⟩

theorem Code.nonzero (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+177) w m)
    (live : Stored domain v w pc m d depth idx 0 xs)
    (row : Table domain (base v) m (v 10) d)
    (avail : readLE m 4 (d.row+12) = count) (small : count ≤ 520000) (enough : depth ≤ count) :
    ∃ t, Link.AtPC text domain s (fuel+5) (start+182) t m ∧
      Final domain v t pc m d count depth idx (base v+33) xs := by
  have := row.rowFits
  let t := finishRegs rv w count
  have load : Link.AtPC text domain s (fuel+5) (start+182) t m := by
    apply hit.then_segment image (by decide)
    rw [code.finish,live.array,show rv.plus d.row 12 = d.row+12 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun j lo hi => row.rowSpan j (by omega) (by omega))
      avail (.tail _ _ _ _)
  have current : Active domain v t pc m d depth := by
    unfold t finishRegs
    iterate 5 refine Active.put ?_ _ _ (by decide)
    exact live.toActive
  have fields (op : Alu) (q : Registers) (n : Nat) :
      let next := finishRegs op q n
      next 10 = op.addWord (op.signed 32 n) 0 ∧ next 11 = op.addWord (q 21) 0 ∧
      next 13 = op.subWord (op.signed 32 n) (q 21) ∧ next 12 = op.plus (q 2) 33 :=
    ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨before,used,left,dst⟩ := fields rv w count
  rw [(sext small).1,(sext small).2] at before
  rw [live.levels,(sext (Nat.le_trans enough small)).2] at used
  rw [(sext small).1,live.levels,sub small enough] at left
  rw [live.sp,live.stack.space.addr (by decide)] at dst
  exact ⟨t,load,current,live.index,before,used,left,dst,live.node⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
