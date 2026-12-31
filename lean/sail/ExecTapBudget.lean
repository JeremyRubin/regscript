import ExecTapShape
import ExecHashCounters
import ExecPolicyVerifyPrice

/-! The depth drives the fixed SHA-256 path cost. The meter stays unchanged if any range or funding check fails. -/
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

structure Meter (domain : Nat → Prop) (v : Registers) (m : RAM) (work : Work) : Prop where
  high : v 2 ≤ v 10
  top : v 10+352 ≤ 2^64
  fields : Mapped domain 352 (v 10)
  spent : readLE m 4 (v 10+16) = work.spent.toNat
  balance : readLE m 4 (v 10+20) = work.remaining.toNat

theorem Meter.slot (h : Meter domain v m work) {k : Nat} (small : k ≤ 348) :
    Mapped domain 4 (v 10+k) := fun i lo hi => h.fields i (by omega) (by omega)

theorem Meter.addr (h : Meter domain v m work) {k : Nat} (small : k < 352) :
    rv.plus (v 10) k = v 10+k := by
  have := h.top
  exact Nat.mod_eq_of_lt (by omega)

theorem price (small : n ≤ 128) :
    rv.plus (rv.plus (rv.right (rv.plus n 9) 3) (rv.left n 2)) 1 = Compute.path 128 n 0 := by
  simp only [rv,add,slli,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Compute.path,Compute.blocks]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  omega

theorem Code.checkDepth (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+55) w m)
    (live : Input domain v w pc m p xs id n)
    (array : w 20 = row) (ptr : w 22 = row) (zero : w 10 = 0)
    (data : SourceOp.Row domain m row storage b idx count) :
    (¬(n ≤ 128 ∧ n ≤ count) ∧ Rejected text domain s start v pc m) ∨
    ((n ≤ 128 ∧ n ≤ count) ∧ ∃ f t, Link.AtPC text domain s f (start+60) t m ∧
      Input domain v t pc m p xs id n ∧ t 20 = row ∧ t 22 = row ∧ t 21 = n ∧ t 10 = count) := by
  have := data.room
  let r := levelsRegs rv w n
  have current : Input domain v r pc m p xs id n :=
    (live.put 21 _ (by decide)).put 11 _ (by decide)
  have limit : Link.AtPC text domain s (fuel+3)
      (if 128 < n then start+203 else start+58) r m := by
    apply hit.then_segment image (by decide)
    rw [code.levels,live.sp,live.stack.space.addr (by decide)]
    refine Link.Reaches.load (live.stack.space.slot (by decide)) live.count ?_
    rw [show rv.plus 0 128 = 128 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at limit
  · exact .inl ⟨by omega,_,r,limit,current.toFrame,zero⟩
  let t := availableRegs r count
  have after : Input domain v t pc m p xs id n := current.put 10 _ (by decide)
  have enough : Link.AtPC text domain s (fuel+3+2)
      (if count < n then start+202 else start+60) t m := by
    apply limit.then_segment image (by decide)
    have a : r 20 = row := array
    have d : r 21 = n := rfl
    rw [code.available,a,show rv.plus row 12 = row+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
    rw [d]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at enough
  · exact .inl ⟨by omega,code.stop image enough after.toFrame⟩
  exact .inr ⟨by omega,_,t,enough,after,array,ptr,rfl,rfl⟩

theorem Code.checkFee (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+60) w m)
    (live : Input domain v w pc m p xs id n) (meter : Meter domain v m work)
    (array : w 20 = d.row) (ptr : w 22 = d.row) (levels : w 21 = n) (available : w 10 = count)
    (small : n ≤ 128) :
    (work.remaining.toNat < Compute.path 128 n 0 ∧ Rejected text domain s start v pc m) ∨
    (Compute.path 128 n 0 ≤ work.remaining.toNat ∧ ∃ f t,
      Link.AtPC text domain s f (start+67) t m ∧ Active domain v t pc m d n ∧
      t 11 = Compute.path 128 n 0 ∧ t 12 = work.remaining.toNat ∧ t 10 = count) := by
  let t := chargeRegs rv w work.remaining.toNat
  have active : Active domain v t pc m d n := by
    unfold t chargeRegs
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact ⟨live.toFrame,live.state,live.dst,array,levels,ptr⟩
  have next : Link.AtPC text domain s (fuel+7)
      (if work.remaining.toNat < Compute.path 128 n 0 then start+202 else start+67) t m := by
    apply hit.then_segment image (by decide)
    rw [code.charge,live.state,meter.addr (by decide)]
    refine Link.Reaches.load (meter.slot (by decide)) meter.balance ?_
    rw [levels,price small]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at next
  · exact .inl ⟨by assumption,code.stop image next active.toFrame⟩
  have fields (op : Alu) (r : Registers) (x : Nat) :
      let q := chargeRegs op r x
      q 11 = op.plus (op.plus (op.right (op.plus (r 21) 9) 3) (op.left (r 21) 2)) 1 ∧
      q 12 = x ∧ q 10 = r 10 := ⟨rfl,rfl,rfl⟩
  obtain ⟨fee,left,same⟩ := fields rv w work.remaining.toNat
  rw [levels,price small] at fee
  exact .inr ⟨by omega,_,t,next,active,fee,left,same.trans available⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
