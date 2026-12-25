import ExecPolicyPackWordCode
import WalkLoopCharge

/-! PACK charges one unit even for an empty magnitude. The ninth
  byte of a signed result requires the second unit. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}
  {helper : Nat}

private theorem WordCode.payWord (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1146) w m)
    (live : Active domain v w pc m) (state : VerifyMachine domain v m work)
    (amount : w 10 = n) (balance : w 11 = work.remaining.toNat) (small : n ≤ 32)
    (paid : n ≤ work.remaining.toNat) :
    let z := receipt v m (bodyCost work n)
    ∃ t, Active domain v t pc z ∧ t 12 = base v+560 ∧ t 13 = w 13 ∧
      Link.AtPC text domain s (fuel+7) (policy+839) t z := by
  have := state.room
  have := state.above
  have := live.stack.top
  let t := put (wordPaid rv w work.spent.toNat) 12 (rv.plus (w 2) 560)
  refine ⟨t, ?_, ?_, rfl, ?_⟩
  · apply live.keep _ (fun i _ hi => receipt_outside _ _ _ _ (by omega))
    unfold t wordPaid
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  · change rv.plus (w 2) 560 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have fields (op : Alu) : wordPaid op w work.spent.toNat 10 =
      op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      wordPaid op w work.spent.toNat 11 = op.subWord (w 11) (w 10) := ⟨rfl, rfl⟩
  apply hit.then_segment image (by decide)
  rw [code.pay, live.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => state.mapped i (by omega) (by omega)) state.spent ?_
  dsimp only
  rw [(fields rv).1, (fields rv).2, amount, balance]
  exact Link.Reaches.store (add_units work.spent small)
    (.store (sub_units work.remaining paid) (.tail _ _ _ _))

theorem WordCode.charge (code : WordCode (loadLinked text 0) policy helper)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1144) w m) (live : Active domain v w pc m)
    (state : VerifyMachine domain v m work) (price : w 10 = VM.units (max 8 xs.length))
    (size : w 13 = xs.length)
    (value : SourceOp.Borrow domain m (base v+560) xs) (small : xs.length ≤ 9) :
    if work.remaining.toNat < VM.units (max 8 xs.length) then Answer text domain s v pc m false
    else
      let z := receipt v m (bodyCost work (VM.units (max 8 xs.length)))
      ∃ k u, Active domain v u pc z ∧ u 12 = base v+560 ∧ u 13 = xs.length ∧
        SourceOp.Borrow domain z (base v+560) xs ∧ Link.AtPC text domain s k (policy+839) u z := by
  have := state.room
  have := state.above
  have := live.stack.top
  let u := put w 11 work.remaining.toNat
  have check : Link.AtPC text domain s (fuel+2)
      (if work.remaining.toNat < VM.units (max 8 xs.length) then policy+987 else policy+1146) u m := by
    apply hit.then_segment image (by decide)
    rw [code.check, live.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => state.mapped i (by omega) (by omega)) state.left ?_
    dsimp only
    rw [price]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Active domain v u pc m := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  split
  · rename_i short
    rw [if_pos short] at check
    exact held.toFrame.abort layout image check
  rename_i enough
  rw [if_neg enough] at check
  obtain ⟨t, active, ptr, len, back⟩ :=
    code.payWord image check held state price rfl (by unfold VM.units; omega) (by omega)
  exact ⟨_, t, active, ptr, len.trans size,
    value.keep (fun i lo hi => receipt_outside _ _ _ _ (by omega)), back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
