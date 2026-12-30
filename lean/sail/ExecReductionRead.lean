import ExecReductionReadVector

/-! The scalar and vector paths arrive with the same unsigned flags
  byte. Only bits 3 through 6 select the mode. Check the mode before
  following the signed word from the linked jump table. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source p q len : Nat}
  {src flags : UInt8} {i : Fin 6}

private theorem indexOf (bits : w 10 = flags.toNat) : mode rv w 12 = flags.toNat / 8 % 16 := by
  change (((w 10 <<< 57) % 2^64) >>> 60) = _
  rw [bits, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem indirect (code : ReductionRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+60) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (table : ReductionTable domain m start) (idx : w 12 = i.val)
    (first : readLE m 8 (base v+8) = p) (size : readLE m 8 (base v+16) = len)
    (second : readLE m 8 (base v+1560) = q) (selector : readLE m 1 (base v+1583) = src.toNat) :
    Link.AtPC text domain s (fuel+10) (start+reductionOffset i.val)
      (inputs rv w q src.toNat (address (start+reductionOffset i.val)) p len) m := by
  have := active.stack.top
  have := active.stack.fits 2
  have addr : ∀ j : Fin 6,
      rv.plus (rv.plus (rv.plus 0x1a000 (2^64-1200)) (rv.left j.val 2)) 0 = reductionSlot j := by
    decide +kernel
  have slot : rv.plus (index rv w) 0 = reductionSlot i := by
    rw [index, idx, addr]
  obtain ⟨read, word, small⟩ := table i
  apply hit.then_segment image (by decide)
  rw [code.jump, active.sp, slot,
    show rv.plus (base v) 1560 = base v+1560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) second ?_
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) selector ?_
  refine Link.Reaches.load read word ?_
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) first ?_
  refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) size ?_
  have go : inputs rv w q src.toNat (address (start+reductionOffset i.val)) p len 12 =
      address (start+reductionOffset i.val) := if_pos small
  dsimp only
  rw [go, target_aligned (by omega) (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

private theorem inputFields (op : Alu) (active : ByteCaller domain v w pc m)
    (q src dest p len : Nat) :
    let t := inputs op w q src dest p len
    Writer domain v t pc m ∧ t 10 = w 10 ∧ t 19 = q ∧ t 11 = src ∧ t 18 = p ∧ t 20 = len := by
  refine ⟨⟨?_, active.machine, active.dest⟩, rfl, rfl, rfl, rfl, rfl⟩
  unfold inputs
  iterate 9 refine Frame.put ?_ _ _ (by decide)
  exact active.toFrame

theorem dispatch (code : ReductionRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+56) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (table : ReductionTable domain m start) (bits : w 10 = flags.toNat)
    (first : readLE m 8 (base v+8) = p) (size : readLE m 8 (base v+16) = len)
    (second : readLE m 8 (base v+1560) = q) (selector : readLE m 1 (base v+1583) = src.toNat) :
    if flags.toNat / 8 % 16 < 6 then
      ∃ u n, Writer domain v u pc m ∧ u 10 = flags.toNat ∧ u 19 = q ∧
        u 11 = src.toNat ∧ u 18 = p ∧ u 20 = len ∧
        Link.AtPC text domain s n (start+reductionOffset (flags.toNat / 8 % 16)) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have held : ByteCaller domain v (mode rv w) pc m := by
    unfold mode
    iterate 3 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  have test := code.guard rv w
  dsimp only at test
  rw [show mode rv w 11 = 5 from rfl, indexOf bits] at test
  split
  · rename_i valid
    rw [if_neg (by omega)] at test
    have next := code.indirect (i := ⟨_, valid⟩) image (hit.then_tail image (by decide) test)
      held mapped table (indexOf bits) first size second selector
    obtain ⟨live, flag, rhs, pivot, lhs, lenReg⟩ :=
      inputFields rv held q src.toNat (address (start+reductionOffset (flags.toNat / 8 % 16))) p len
    exact ⟨_, _, live, flag.trans bits, rhs, pivot, lhs, lenReg, next⟩
  rename_i invalid
  rw [if_pos (by omega)] at test
  exact DigitsCharge.reject byteCode layout image (hit.then_tail image (by decide) test) held.toFrame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionRead
