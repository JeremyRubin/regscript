import ExecPolicyTimelockCheckAbsolute

/-! The relative checks reject version zero or one, a disabled
  sequence and the wrong clock before comparing the requested delay
  with the sequence's low 16 bits. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {policy pc fuel table amount : Nat} {ctx : VM.Context} {kind : UInt8}

private theorem CheckCode.runClock (code : CheckCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+721) w m)
    (frame : Frame domain v w pc m) (value : w 12 = amount)
    (seq : w 13 = ctx.sequence.toNat)
    (op : w 18 = kind.toNat) (valid : kind = 0x12 ∨ kind = 0x1d) :
    Checked text domain s v pc policy m
      (ctx.sequence.toNat.testBit 22 == (kind == 0x1d) && amount ≤ ctx.sequence.toNat % 65536) := by
  have first := code.clock rv w
  dsimp only at first
  simp only [wrongClock op seq valid] at first
  let t := testClock rv w
  have kept : Frame domain v t pc m := by
    unfold t testClock
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  cases clock : (ctx.sequence.toNat.testBit 22 == (kind == 0x1d)) with
  | false =>
    rw [if_pos clock] at first
    exact Checked.reject layout image (hit.then_tail image (by decide) first) kept
  | true =>
    rw [if_neg (by rw [clock]; decide)] at first
    have next := (hit.then_tail image (by decide) first).then_tail image (by decide)
      (code.relative rv t)
    refine ⟨_, _, ?_, testRelative.value (show t 13 = ctx.sequence.toNat from seq)
      (show t 12 = amount from value), next⟩
    unfold testRelative
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact kept

theorem CheckCode.runRelative (code : CheckCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+716) w m)
    (frame : Frame domain v w pc m) (input : Input domain m table ctx)
    (ptr : w 11 = table) (value : w 12 = amount)
    (seq : w 13 = rv.signed 32 ctx.sequence.toNat)
    (op : w 18 = kind.toNat) (valid : kind = 0x12 ∨ kind = 0x1d) :
    Checked text domain s v pc policy m (allows ctx kind amount) := by
  let version := (ctx.version % (2^32)).toNat
  let t := startRelative rv w version
  have first : Link.AtPC text domain s (fuel+4)
      (if version < 2 then policy+855 else policy+720) t m := by
    have := input.room
    apply hit.then_segment image (by decide)
    rw [code.version, ptr, show rv.plus table 8 = table+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => input.mapped i (by omega) (by omega)) input.version ?_
    dsimp only
    simp only [show rv.plus 0 2 = 2 by decide, oldVersion]
    unfold version
    split <;> exact .tail _ _ _ _
  have kept : Frame domain v t pc m := by
    unfold t startRelative
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have result : allows ctx kind amount =
      ((version ≥ 2 && ctx.sequence.toNat < 2^31) &&
        (ctx.sequence.toNat.testBit 22 == (kind == 0x1d) && amount ≤ ctx.sequence.toNat % 65536)) := by
    rcases valid with rfl | rfl <;> rfl
  rw [result]
  by_cases old : version < 2
  · rw [if_pos old] at first
    rw [decide_eq_false (Nat.not_le_of_lt old)]
    exact ⟨_, t, kept, rfl, first⟩
  rw [if_neg old] at first
  rw [decide_eq_true (Nat.le_of_not_gt old)]
  have second := code.disabled rv t
  simp only [show t 13 = rv.signed 32 ctx.sequence.toNat from seq, disabledSequence] at second
  by_cases live : ctx.sequence.toNat < 2^31
  · rw [if_neg (fun h => h live)] at second
    rw [decide_eq_true live]
    have raw : rv.signed 32 ctx.sequence.toNat = ctx.sequence.toNat := if_pos live
    exact code.runClock (ctx := ctx) layout image (first.then_tail image (by decide) second)
      kept value (seq.trans raw) op valid
  rw [if_pos live] at second
  rw [decide_eq_false live]
  exact ⟨_, t, kept, rfl, first.then_tail image (by decide) second⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
