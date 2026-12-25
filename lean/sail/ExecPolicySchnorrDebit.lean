import ExecPolicySchnorrCallCode

/-! The receipt changes even if the service pointer turns out to
  be null. Keep the two dynamic lengths live through the table lookup. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel table cost target user key sig msg : Nat} {work : Work}

private theorem chargeFields (op : Alu) (w : Registers) (spent table : Nat) :
    let t := chargeRegs op w spent table
    Preserved w t ∧ t 10 = op.plus (op.signed 32 spent) (w 10) ∧
      t 11 = op.subWord (w 11) (w 10) ∧ t 12 = table ∧ t 13 = w 13 ∧ t 15 = w 15 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold chargeRegs
  iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem CallCode.debit (code : CallCode (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1109) w m)
    (live : Active domain v w pc m) (state : VerifyMachine domain v m work)
    (price : w 10 = cost) (left : w 11 = work.remaining.toNat) (enough : cost ≤ work.remaining.toNat)
    (ptr : readLE m 8 (v 10+8) = table) :
    let a := receipt v m (bodyCost work cost)
    ∃ t, Active domain v t pc a ∧ t 12 = table ∧ t 13 = w 13 ∧ t 15 = w 15 ∧
      Link.AtPC text domain s (fuel+6) (policy+1115) t a := by
  have := state.room
  have := state.above
  obtain ⟨held,spent,balance,reg,k,l⟩ := chargeFields rv w work.spent.toNat table
  refine ⟨_,live.keep held ?_,reg,k,l,?_⟩
  · intro i lo hi
    unfold receipt
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  apply hit.then_segment image (by decide)
  rw [code.charge, live.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => state.mapped i (by omega) (by omega)) state.spent ?_
  refine Link.Reaches.load (fun i lo hi => state.mapped i (by omega) (by omega)) ptr ?_
  dsimp only
  rw [spent,balance,price,left]
  exact Link.Reaches.store (addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (.store (sub_units work.remaining enough) (.tail _ _ _ _))

theorem CallCode.lookup (code : CallCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1115) w m)
    (live : Active domain v w pc m) (ptr : w 12 = table)
    (room : table+64 < 2^64) (mapped : Mapped domain 8 (table+64))
    (service : readLE m 8 (table+64) = target) :
    if target = 0 then Answer text domain s v pc m false
    else
      ∃ t, Active domain v t pc m ∧ t 6 = target ∧ t 12 = table ∧
        t 13 = w 13 ∧ t 15 = w 15 ∧
        Link.AtPC text domain s (fuel+2) (policy+1117) t m := by
  let t := put w 6 target
  have active : Active domain v t pc m :=
    live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  have next : Link.AtPC text domain s (fuel+2)
      (if target = 0 then policy+987 else policy+1117) t m := by
    apply hit.then_segment image (by decide)
    rw [code.query,ptr,show rv.plus table 64 = table+64 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load mapped service ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i present
  · rw [if_pos present] at next
    exact active.toFrame.abort layout image next
  rw [if_neg present] at next
  exact ⟨t,active,rfl,ptr,rfl,rfl,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
