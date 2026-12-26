import ExecSighashDebit
import RegScript.CCrypto

/-! Check the seven valid type bytes and recover the site modifier
  from the original operand, even when a register supplied the type. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start source byte fuel len p : Nat} {operand flag : UInt8}
  {rest : Bytes} {work : Work}

open VM.CCrypto

private theorem flagCases (flag : UInt8) :
    let idx := (sighashSlot flag).toNat
    let check := rv.mask (rv.plus flag.toNat 127) 255
    if flag.toNat < 4 then idx < 7 ∧ flag.toNat = idx
    else if 2 < check then ¬ idx < 7
    else idx < 7 ∧ rv.plus flag.toNat (2^64-125) = idx := by
  have table : ∀ i : Fin 256,
      let idx := (sighashSlot i.val.toUInt8).toNat
      let check := rv.mask (rv.plus i.val 127) 255
      if i.val < 4 then idx < 7 ∧ i.val = idx
      else if 2 < check then ¬ idx < 7
      else idx < 7 ∧ rv.plus i.val (2^64-125) = idx := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using table ⟨flag.toNat,flag.toNat_lt⟩

private theorem FlagCode.highIndex (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+127) w m)
    (active : ByteCaller domain v w pc m) (value : w 14 = flag.toNat)
    (mask : w 19 = flag.toNat) (big : ¬ flag.toNat < 4) :
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ByteCaller domain v u pc m ∧ u 14 = flag.toNat ∧
        u 19 = (sighashSlot flag).toNat ∧ Link.AtPC text domain s n (start+132) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have valid := flagCases flag
  dsimp only at valid
  rw [if_neg big] at valid
  let r := largeRegs rv w
  have kept : ByteCaller domain v r pc m := by
    unfold r largeRegs
    iterate 3 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  have high := code.large rv w
  have larger (op : Alu) : largeRegs op w 10 = op.mask (op.plus (w 14) 127) 255 ∧
      largeRegs op w 19 = w 19 := ⟨rfl,rfl⟩
  have check : largeRegs rv w 10 = rv.mask (rv.plus flag.toNat 127) 255 := by
    rw [(larger rv).1,value]
  dsimp only at high
  rw [check,show largeRegs rv w 11 = 2 from rfl] at high
  split at valid <;> rename_i range
  · rw [if_pos range] at high
    rw [if_neg valid]
    exact abort bytes layout image (hit.then_tail image (by decide) high) kept
  rw [if_neg range] at high
  rw [if_pos valid.1]
  have step := code.rebase rv r
  rw [show r 19 = flag.toNat from (larger rv).2.trans mask,valid.2] at step
  have finish := (hit.then_tail image (by decide) high).then_tail image (by decide) step
  exact ⟨_,_,⟨kept.toFrame.put 19 _ (by decide),kept.machine,kept.dest,kept.reader⟩,
    value,rfl,finish⟩

theorem FlagCode.index (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+124) w m)
    (active : ByteCaller domain v w pc m) (value : w 14 = flag.toNat) :
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ByteCaller domain v u pc m ∧ u 14 = flag.toNat ∧
        u 19 = (sighashSlot flag).toNat ∧ Link.AtPC text domain s n (start+132) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let t := smallRegs rv w
  have live : ByteCaller domain v t pc m :=
    ⟨(active.toFrame.put 19 _ (by decide)).put 10 _ (by decide),
      active.machine,active.dest,active.reader⟩
  have fields (op : Alu) : smallRegs op w 19 = op.mask (w 14) 255 ∧
      smallRegs op w 10 = op.plus 0 4 := ⟨rfl,rfl⟩
  have masked : smallRegs rv w 19 = flag.toNat := by
    rw [(fields rv).1,value]
    exact (Nat.and_two_pow_sub_one_eq_mod flag.toNat 8).trans (Nat.mod_eq_of_lt flag.toNat_lt)
  have test := code.small rv w
  dsimp only at test
  rw [masked,show smallRegs rv w 10 = 4 from rfl] at test
  have valid := flagCases flag
  dsimp only at valid
  by_cases small : flag.toNat < 4
  · rw [if_pos small] at test valid
    rw [if_pos valid.1]
    exact ⟨t,_,live,value,masked.trans valid.2,hit.then_tail image (by decide) test⟩
  rw [if_neg small] at test valid
  have next := hit.then_tail image (by decide) test
  exact code.highIndex bytes layout image next live value masked small

theorem FlagCode.route (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+132) w m)
    (active : ByteCaller domain v w pc m) (value : w 14 = flag.toNat)
    (index : w 19 = (sighashSlot flag).toNat)
    (slot : readLE m 1 (base v+16) = operand.toNat) (mapped : Mapped domain 1 (base v+16)) :
    ∃ u n, ByteCaller domain v u pc m ∧ u 14 = flag.toNat ∧
      u 19 = (sighashSlot flag).toNat ∧
      (if operand &&& 0x40 == 0 then
        u 12 = 2^64-1 ∧ Link.AtPC text domain s n (start+404) u m
      else Link.AtPC text domain s n (start+398) u m) := by
  let t := put (put w 10 operand.toNat) 10 (rv.mask operand.toNat 64)
  have live : ByteCaller domain v t pc m := by
    unfold t
    iterate 2 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  have := active.stack.fits 2
  have := active.stack.top
  have step : Link.AtPC text domain s (fuel+3)
      (if operand &&& 0x40 == 0 then start+135 else start+398) t m := by
    apply hit.then_segment image (by decide)
    rw [code.modifier,active.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped slot ?_
    dsimp only
    have test : t 10 = 0 ↔ (operand &&& 0x40 == 0) = true := by
      rw [beq_iff_eq,← UInt8.toNat_inj]
      rfl
    dsimp only [t] at test
    simp only [ne_eq,test,ite_not]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases no : (operand &&& 0x40 == 0) = true
  · rw [if_pos no] at step
    simp only [if_pos no]
    exact ⟨_,_,live.temp 12 _ (by decide),value,index,rfl,
      step.then_tail image (by decide) (code.defaultSite rv t)⟩
  rw [if_neg no] at step
  simp only [if_neg no]
  exact ⟨t,_,live,value,index,step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
