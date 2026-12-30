import ExecPolicyArithResult

/-! Both witness loads pass an eight-byte word to rs_write_value. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Arith

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc policy fuel addr operand writer ptr x : Nat} {m : RAM}

/-- The upper slot holds the LOAD32 word. The lower slot is used by
    LOADCOMPACT. Both enter the length setup with the span in a2. -/
def Writer (code : List Insn) (policy : Nat) : Prop :=
  ∀ w, runSegment code rv 16 (policy+703) w =
    emit rv (w 2+560) (w 10) (.tail (address (policy+719))
      (put (diffRegs rv w (w 10)) 12 (rv.plus (w 2) 576)))

theorem write (wide : Bool) (code : ResultCode (loadLinked text 0) policy)
    (move : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + if wide then 719 else 215) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (pointer : w 12 = ptr) (value : SourceOp.Borrow domain m ptr (ReleaseWords.word x)) :
    ∃ n u, Move.Write domain v u pc policy m ptr (ReleaseWords.word x) ∧
      (∀ i, u i < 2^64) ∧ Link.AtPC text domain s n writer u m := by
  have next := hit.then_tail image (by decide) (code.size wide rv w)
  have active := frame.put 13 (rv.plus 0 8) (by decide)
  have len : (ReleaseWords.word x).length = 8 := by simp [ReleaseWords.word]
  obtain ⟨u, args, entered⟩ := move.transfer image next active machine dst pointer len.symm value
  refine ⟨_, u, args, Size.AtWord.fits entered frame.stack.fits ?_, entered⟩
  intro i other
  exact args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem Writer.run (code : Writer (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+703) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (number : w 10 = x) :
    let a := output (base v+560) m x false
    ∃ u, Frame domain v u pc a ∧ u 8 = v 10 ∧ u 9 = v 13 ∧ u 12 = base v+576 ∧
      SourceOp.Borrow domain a (base v+576) (ReleaseWords.word x) ∧
      Link.AtPC text domain s (fuel+16) (policy+719) u a := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have room : base v+560+24 < 2^64 := by omega
  let u := put (diffRegs rv w x) 12 (base v+576)
  have held : Frame domain v u pc m := by
    unfold u diffRegs
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact frame
  refine ⟨u, held.keep (.refl _) (fun _ lo _ => output.keep (by omega)), machine, dst, rfl,
    output.value room (fun k lo hi => frame.stack.mapped k (by omega) (by omega)), ?_⟩
  apply hit.then_segment image (by decide)
  rw [code, number, frame.sp, show rv.plus (base v) 576 = base v+576 from Nat.mod_eq_of_lt (by omega)]
  exact emit.reaches room (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
