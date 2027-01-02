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
    (hit : Link.AtPC text domain s fuel (start+369) w m)
    (active : ByteCaller domain v w pc m) (value : rv.mask (w 11) 255 = flag.toNat)
    (mode : Unpositioned w operand) (mask : w 19 = flag.toNat) (big : ¬ flag.toNat < 4) :
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ByteCaller domain v u pc m ∧ rv.mask (u 11) 255 = flag.toNat ∧
        u 19 = (sighashSlot flag).toNat ∧ Unpositioned u operand ∧
        Link.AtPC text domain s n (start+374) u m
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
  have larger (op : Alu) : largeRegs op w 10 = op.mask (op.plus (w 11) 127) 255 ∧
      largeRegs op w 19 = w 19 := ⟨rfl,rfl⟩
  have check : largeRegs rv w 10 = rv.mask (rv.plus flag.toNat 127) 255 := by
    rw [(larger rv).1, ← value]
    have byte (i : Nat) : rv.mask i 255 = i % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    simp only [byte]
    change ((w 11 + 127) % 2^64) % 256 = ((w 11 % 256 + 127) % 2^64) % 256
    omega
  dsimp only at high
  rw [check,show largeRegs rv w 12 = 2 from rfl] at high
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
    value,rfl,mode,finish⟩

theorem FlagCode.index (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+366) w m)
    (active : ByteCaller domain v w pc m) (value : rv.mask (w 11) 255 = flag.toNat)
    (mode : Unpositioned w operand) :
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ByteCaller domain v u pc m ∧ rv.mask (u 11) 255 = flag.toNat ∧
        u 19 = (sighashSlot flag).toNat ∧ Unpositioned u operand ∧
        Link.AtPC text domain s n (start+374) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let t := smallRegs rv w
  have live : ByteCaller domain v t pc m :=
    ⟨(active.toFrame.put 19 _ (by decide)).put 10 _ (by decide),
      active.machine,active.dest,active.reader⟩
  have fields (op : Alu) : smallRegs op w 19 = op.mask (w 11) 255 ∧
      smallRegs op w 10 = op.plus 0 4 := ⟨rfl,rfl⟩
  have masked : smallRegs rv w 19 = flag.toNat := by
    rw [(fields rv).1,value]
  have test := code.small rv w
  dsimp only at test
  rw [masked,show smallRegs rv w 10 = 4 from rfl] at test
  have valid := flagCases flag
  dsimp only at valid
  by_cases small : flag.toNat < 4
  · rw [if_pos small] at test valid
    rw [if_pos valid.1]
    exact ⟨t,_,live,value,masked.trans valid.2,mode,hit.then_tail image (by decide) test⟩
  rw [if_neg small] at test valid
  have next := hit.then_tail image (by decide) test
  exact code.highIndex bytes layout image next live value mode masked small

theorem FlagCode.route (code : FlagCode (loadLinked text 0) start source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+374) w m)
    (active : ByteCaller domain v w pc m) (value : rv.mask (w 11) 255 = flag.toNat)
    (index : w 19 = (sighashSlot flag).toNat)
    (mode : Unpositioned w operand) :
    ∃ u n, ByteCaller domain v u pc m ∧ rv.mask (u 11) 255 = flag.toNat ∧
      u 19 = (sighashSlot flag).toNat ∧
      (if operand &&& 0x40 == 0 then
        u 12 = 2^64-1 ∧ Link.AtPC text domain s n (start+482) u m
      else Link.AtPC text domain s n (start+375) u m) := by
  have step := code.modifier w
  by_cases no : (operand &&& 0x40 == 0) = true
  · rw [if_pos (mode.mpr no)] at step
    simp only [if_pos no]
    have done := (hit.then_tail image (by decide) step).then_tail image (by decide)
      (code.defaultSite rv w)
    exact ⟨_,_,active.temp 12 _ (by decide),value,index,rfl,done⟩
  rw [if_neg (fun yes => no (mode.mp yes))] at step
  simp only [if_neg no]
  exact ⟨w,_,active,value,index,hit.then_tail image (by decide) step⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
