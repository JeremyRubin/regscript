import ExecSighashFlagCode
import ExecJoinBitsReadLength
import ExecPolicyVerifyCharge
import WalkLoopCharge

/-! Price the flag read before accessing a register. The signed word
  load does not change the unsigned comparison against 25. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start source byte fuel len p : Nat} {operand flag : UInt8}
  {rest : Bytes} {work : Work}

theorem abort (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+825) w m) (active : ByteCaller domain v w pc m) :
    PolicyOp.Answer text domain s v pc m false :=
  (active.temp 10 _ (by decide)).failed layout image
    (hit.then_tail image (by decide) (bytes.zero rv w)) rfl

private theorem subPrice (x : UInt32) (enough : 25 ≤ x.toNat) :
    rv.low (rv.plus (rv.signed 32 x.toNat) (2^64-25)) = (x-(25 : Nat).toUInt32).toNat := by
  have := x.toNat_lt
  have le : (25 : Nat).toUInt32 ≤ x := UInt32.le_iff_toNat_le.mpr enough
  simp only [rv, add, sx, UInt32.toNat_sub_of_le _ _ le,
    show (25 : Nat).toUInt32.toNat = 25 from rfl]
  split <;> omega

private theorem clearModifier (b : UInt8) :
    rv.mask b.toNat (2^64-65) = (b &&& 0xbf).toNat := by
  have small : b.toNat &&& 255 = b.toNat :=
    (Nat.and_two_pow_sub_one_eq_mod b.toNat 8).trans (Nat.mod_eq_of_lt b.toNat_lt)
  change b.toNat &&& (2^64-65) = _
  rw [← small, Nat.and_assoc]
  rfl

private theorem selectRegister (src : UInt8) :
    let i := rv.mask (rv.plus src.toNat (2^64-16)) 255
    (14 < i ↔ ¬ (16 ≤ src.toNat ∧ src.toNat < 31)) ∧
      ((16 ≤ src.toNat ∧ src.toNat < 31) → i = src.toNat-16) := by
  have := src.toNat_lt
  dsimp only
  rw [show ∀ x, rv.mask x 255 = x%256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8]
  simp only [rv, add]
  omega

private theorem FlagCode.funds (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+102) w m)
    (active : ByteCaller domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work) :
    Link.AtPC text domain s (fuel+3)
      (if 25 ≤ work.remaining.toNat then start+105 else start+825)
      (balanceRegs rv w work.remaining.toNat) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.balance,active.machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  have fields (op : Alu) :
      let t := balanceRegs op w work.remaining.toNat
      t 10 = op.signed 32 work.remaining.toNat ∧ t 11 = op.plus 0 25 := ⟨rfl,rfl⟩
  have test : rv.signed 32 work.remaining.toNat < rv.plus 0 25 ↔ work.remaining.toNat < 25 := by
    have := work.remaining.toNat_lt
    simp only [rv, add, sx]
    split <;> omega
  dsimp only
  rw [(fields rv).1,(fields rv).2]
  simp only [test]
  split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _

private theorem FlagCode.charge (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+105) w m)
    (active : ByteCaller domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (enough : 25 ≤ work.remaining.toNat) (left : w 10 = rv.signed 32 work.remaining.toNat)
    (slot : readLE m 1 (base v+16) = operand.toNat)
    (mapped : Mapped domain 1 (base v+16)) :
    let a := receipt v m (bodyCost work 25)
    let src := operand &&& 0xbf
    ∃ u, ByteCaller domain v u pc a ∧ u 14 = src.toNat ∧
      ((16 ≤ src.toNat ∧ src.toNat < 31) → u 11 = src.toNat-16) ∧
      Link.AtPC text domain s (fuel+11)
        (if 16 ≤ src.toNat ∧ src.toNat < 31 then start+116 else start+126) u a := by
  have := data.room
  have := data.above
  have := active.stack.top
  have := active.stack.fits 2
  have fields (op : Alu) :
      let t := charged op w work.spent.toNat operand.toNat
      t 15 = op.plus (op.signed 32 work.spent.toNat) 25 ∧
      t 10 = op.plus (w 10) (2^64-25) ∧ t 13 = op.plus 0 14 ∧
      t 14 = op.mask operand.toNat (2^64-65) ∧
      t 11 = op.mask (op.plus (op.mask operand.toNat (2^64-65)) (2^64-16)) 255 :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨spent,balance,limit,mask,sel⟩ := fields rv
  rw [left] at balance
  rw [clearModifier] at mask sel
  obtain ⟨test,index⟩ := selectRegister (operand &&& 0xbf)
  let t := charged rv w work.spent.toNat operand.toNat
  have live : ByteCaller domain v t pc m := by
    unfold t charged
    iterate 8 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  refine ⟨t,⟨live.toFrame.keep (Preserved.refl _) (fun i lo hi =>
    receipt_outside _ _ _ _ (by omega)),live.machine,live.dest,live.reader⟩,mask,
    fun h => sel.trans (index h),?_⟩
  apply hit.then_segment image (by decide)
  rw [code.debit,active.machine,active.sp,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent
    (.load mapped slot ?_)
  dsimp only
  rw [spent,balance,limit,sel,show rv.plus 0 14 = 14 from rfl]
  simp only [test,ite_not]
  refine Link.Reaches.store (PolicyOp.addPrice work.spent (by decide : 25 < 2^32))
    (.store (subPrice work.remaining enough) ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

theorem FlagCode.pay (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+102) w m)
    (active : ByteCaller domain v w pc m)
    (data : PolicyOp.VerifyMachine domain v m work)
    (slot : readLE m 1 (base v+16) = operand.toNat)
    (mapped : Mapped domain 1 (base v+16)) :
    if 25 ≤ work.remaining.toNat then
      let a := receipt v m (bodyCost work 25)
      let src := operand &&& 0xbf
      ∃ u n, ByteCaller domain v u pc a ∧ u 14 = src.toNat ∧
        ((16 ≤ src.toNat ∧ src.toNat < 31) → u 11 = src.toNat-16) ∧
        Link.AtPC text domain s n
          (if 16 ≤ src.toNat ∧ src.toNat < 31 then start+116 else start+126) u a
    else PolicyOp.Answer text domain s v pc m false := by
  have funds := code.funds image hit active data
  have live : ByteCaller domain v (balanceRegs rv w work.remaining.toNat) pc m :=
    (active.temp _ _ (by decide)).temp _ _ (by decide)
  split <;> rename_i enough
  · rw [if_pos enough] at funds
    obtain ⟨u,ready⟩ := code.charge image funds live data enough rfl slot mapped
    exact ⟨u,_,ready⟩
  rw [if_neg enough] at funds
  exact abort bytes layout image funds live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
