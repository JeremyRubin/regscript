import ExecTapIndex
import SourceRingRow

/-! A linked fixed-width SHA bank has width and stride both equal to 32. The stride check masks the row pointer to zero on failure. -/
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

private theorem addressOf (small : id < 64) (room : pool+1592 ≤ 2^64) :
    rv.plus pool (rv.minus (rv.left id 5) (rv.left id 3)) = pool+24 * id := by
  simp only [rv,add,sub,slli,Nat.shiftLeft_eq]
  omega

private theorem signedEq (n : Nat) : rv.signed 32 n = 32 ↔ n = 32 := by
  simp only [rv,sx]
  split <;> omega

private theorem selectRow (room : row < 2^64) (small : n < 2^32) :
    rv.mask (rv.plus (rv.ltU 0 (rv.plus (rv.signed 32 n) (2^64-32))) (2^64-1)) row =
      if n = 32 then row else 0 := by
  have eq : rv.ltU 0 (rv.plus (rv.signed 32 n) (2^64-32)) = if n = 32 then 0 else 1 := by
    simp only [rv,sltu,sx,add]
    split <;> split <;> split <;> omega
  rw [eq]
  split
  · change (2^64-1) &&& row = _
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt room]
  exact Nat.zero_and _

theorem Code.shape (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+41) w m)
    (live : Input domain v w pc m p xs id n) (sel : w 10 = id) (table : w 22 = pool)
    (rows : Pool domain (v 10) pool banks m) (valid : id < banks) (nonzero : 0 < pool)
    (data : SourceOp.Row domain m (pool+24 * id) storage b idx count) :
    (¬(b.width = 32 ∧ b.stride = 32) ∧ Rejected text domain s start v pc m) ∨
    ((b.width = 32 ∧ b.stride = 32) ∧ ∃ f t,
      Link.AtPC text domain s f (start+55) t m ∧ Input domain v t pc m p xs id n ∧
      t 20 = pool+24 * id ∧ t 22 = pool+24 * id ∧ t 10 = 0) := by
  have := rows.small
  have := data.room
  have addr := addressOf (id := id) (by omega) rows.room
  let r := widthRegs rv w b.width
  have current : Input domain v r pc m p xs id n := by
    unfold r widthRegs
    iterate 6 refine Input.put ?_ _ _ (by decide)
    exact live
  have row : r 22 = pool+24 * id := by
    have fields (op : Alu) (v : Registers) (x : Nat) :
        widthRegs op v x 22 = op.plus (v 22) (op.minus (op.left (v 10) 5) (op.left (v 10) 3)) := rfl
    exact (fields rv w b.width).trans (by rw [table,sel,addr])
  have widthCheck : Link.AtPC text domain s (fuel+7)
      (if b.width ≠ 32 then start+202 else start+48) r m := by
    apply hit.then_segment image (by decide)
    rw [code.width,sel,table,addr,
      show rv.plus (pool+24 * id) 16 = pool+24 * id+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => data.mapped j (by omega) (by omega)) data.width ?_
    have eq : (rv.signed 32 b.width ≠ rv.plus 0 32) ↔ b.width ≠ 32 := not_congr (signedEq b.width)
    by_cases wide : b.width ≠ 32
    · rw [if_pos wide,if_pos (eq.mpr wide)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg wide,if_neg (mt eq.mp wide)]
    exact Link.Reaches.tail _ _ _ _
  split at widthCheck
  · exact .inl ⟨by omega, code.stop image widthCheck current.toFrame⟩
  have small : b.stride < 2^32 :=
    data.stride ▸ read_fits m 4 (pool+24 * id+20)
  have choose := selectRow (row := pool+24 * id) (by omega) small
  let t := strideRegs rv r b.stride
  have after : Input domain v t pc m p xs id n := by
    unfold t strideRegs
    iterate 6 refine Input.put ?_ _ _ (by decide)
    exact current
  have strideCheck : Link.AtPC text domain s (fuel+7+7)
      (if b.stride = 32 then start+55 else start+203) t m := by
    apply widthCheck.then_segment image (by decide)
    rw [code.stride,row,
      show rv.plus (pool+24 * id) 20 = pool+24 * id+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => data.mapped j (by omega) (by omega)) data.stride ?_
    rw [choose]
    by_cases fixed : b.stride = 32
    · simp only [if_pos fixed,if_neg (show pool+24 * id ≠ 0 by omega)]
      exact Link.Reaches.tail _ _ _ _
    simp only [if_neg fixed,↓reduceIte]
    exact Link.Reaches.tail _ _ _ _
  have unchanged (op : Alu) (v : Registers) (x : Nat) :
      strideRegs op v x 22 = v 22 ∧ strideRegs op v x 10 = op.plus 0 0 := ⟨rfl,rfl⟩
  obtain ⟨saved,zero⟩ := unchanged rv r b.stride
  split at strideCheck
  · rename_i fixed
    have out : t 20 = pool+24 * id := by
      have fields (op : Alu) (v : Registers) (x : Nat) :
          strideRegs op v x 20 = op.mask (op.plus (op.ltU 0 (op.plus (op.signed 32 x)
            (2^64-32))) (2^64-1)) (v 22) := rfl
      exact (fields rv r b.stride).trans (by rw [row,choose,if_pos fixed])
    exact .inr ⟨⟨by omega,fixed⟩,_,t,strideCheck,after,out,saved.trans row,zero⟩
  exact .inl ⟨by omega,_,t,strideCheck,after.toFrame,zero⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
