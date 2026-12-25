import ExecHashChainPrice
import WalkLoopCharge

/-! Debit both meter words before choosing the digest path or passing
  the original state to the writer when no rounds remain. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc start fuel n first stop width size total cost p : Nat} {work : Work}

private theorem ChainFeeCode.paid (code : ChainFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+324) w m)
    (args : ChainArgs domain v w pc m n first stop width size total)
    (data : PolicyOp.VerifyMachine domain v m work) (index : first ≤ 255)
    (price : w 10 = cost) (left : w 11 = work.remaining.toNat)
    (enough : cost ≤ work.remaining.toNat) :
    let a := receipt v m (bodyCost work cost)
    ∃ t, ChainArgs domain v t pc a n first stop width size total ∧
      Link.AtPC text domain s (fuel+7) (if first = stop then start+331 else start+333) t a := by
  have fields (op : Alu) :
      let t := chainDebit op w work.spent.toNat
      t 10 = op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      t 11 = op.subWord (w 11) (w 10) ∧ t 13 = op.addWord (w 19) 0 := ⟨rfl,rfl,rfl⟩
  have held : Preserved w (chainDebit rv w work.spent.toNat) := by
    unfold chainDebit
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have cast : rv.addWord (w 19) 0 = first := by
    rw [args.first]
    simp only [rv, addw, sx]
    split <;> omega
  have := data.above
  have := data.room
  refine ⟨_,args.keep held rfl rfl rfl (fun i lo hi => receipt_outside _ _ _ _ (by omega)),?_⟩
  apply hit.then_segment image (by decide)
  rw [code.debit,args.machine,show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
  dsimp only
  obtain ⟨spent,balance,firstEq⟩ := fields rv
  rw [spent,balance,firstEq,cast,args.stop,price,left]
  refine Link.Reaches.store (PolicyOp.addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (.store (sub_units work.remaining enough) ?_)
  split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _

private theorem ChainFeeCode.seedOnly (code : ChainFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+331) w m)
    (args : ChainArgs domain v w pc m n first first width size total)
    (ptr : readLE m 8 (base v+32) = p) :
    ∃ t, ChainArgs domain v t pc m n first first width size total ∧ t 12 = p ∧
      Link.AtPC text domain s (fuel+2) (start+512) t m := by
  have := args.stack.top
  have := args.stack.fits 2
  refine ⟨put w 12 p, ⟨args.toFrame.put 12 p (by decide),args.machine,args.dst,args.width,
    args.size,args.first,args.stop,args.rounds,args.total,fun ne => False.elim (ne rfl)⟩, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.empty,args.sp,show rv.plus (base v) 32 = base v+32 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega))
    ptr (.tail _ _ _ _)

theorem ChainFeeCode.pay (code : ChainFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+322) w m)
    (args : ChainArgs domain v w pc m n first stop width size total)
    (data : PolicyOp.VerifyMachine domain v m work) (index : first ≤ 255)
    (price : w 10 = cost) (ptr : readLE m 8 (base v+32) = p) :
    if cost ≤ work.remaining.toNat then
      let a := receipt v m (bodyCost work cost)
      ∃ u k, ChainArgs domain v u pc a n first stop width size total ∧
        (first = stop → u 12 = p) ∧
        Link.AtPC text domain s k (if first = stop then start+512 else start+333) u a
    else PolicyOp.Answer text domain s v pc m false := by
  let r := put w 11 work.remaining.toNat
  have live : ChainArgs domain v r pc m n first stop width size total :=
    args.keep (.put_reg _ _ _ rfl) rfl rfl rfl (fun _ _ _ => rfl)
  have := data.room
  have test : Link.AtPC text domain s (fuel+2)
      (if work.remaining.toNat < cost then start+353 else start+324) r m := by
    apply hit.then_segment image (by decide)
    rw [code.balance,args.machine,show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    dsimp only
    rw [price]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i enough
  case isFalse =>
    rw [if_pos (Nat.lt_of_not_ge enough)] at test
    exact live.toFrame.abort layout image test
  rw [if_neg (Nat.not_lt_of_ge enough)] at test
  obtain ⟨u,charged,next⟩ := code.paid image test live data index price rfl enough
  by_cases empty : first = stop
  · rw [if_pos empty] at next ⊢
    subst stop
    have := args.stack.top
    have := data.above
    have source : readLE (receipt v m (bodyCost work cost)) 8 (base v+32) = p :=
      (read_same _ _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))).trans ptr
    obtain ⟨_,ready,src,target⟩ := code.seedOnly image next charged source
    exact ⟨_,_,ready,fun _ => src,target⟩
  rw [if_neg empty] at next ⊢
  exact ⟨_,_,charged,fun eq => False.elim (empty eq),next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
