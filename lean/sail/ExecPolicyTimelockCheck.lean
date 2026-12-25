import ExecPolicyTimelockCheckRelative

/-! Read the actual sequence number before selecting the absolute
  or relative comparison. Every path returns through the policy frame
  with the transaction table and all memory unchanged. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {policy pc fuel table amount : Nat} {ctx : VM.Context} {kind : UInt8}

theorem CheckCode.run (code : CheckCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+812) w m)
    (frame : Frame domain v w pc m) (input : Input domain m table ctx)
    (ptr : w 11 = table) (value : w 12 = amount) (op : w 18 = kind.toNat)
    (valid : kind = 0x11 ∨ kind = 0x12 ∨ kind = 0x1c ∨ kind = 0x1d) :
    ∃ n u, Frame domain v u pc m ∧ u 10 = (allows ctx kind amount).toNat ∧
      Link.AtPC text domain s n (policy+988) u m := by
  let t := startSequence rv w ctx.sequence.toNat
  have first : Link.AtPC text domain s (fuel+4)
      (if 27 < kind.toNat then policy+855 else policy+816) t m := by
    have := input.room
    apply hit.then_segment image (by decide)
    rw [code.sequence, ptr, show rv.plus table 16 = table+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => input.mapped i (by omega) (by omega)) input.sequence ?_
    dsimp only
    simp only [op, show rv.plus 0 27 = 27 by decide,
      show rv.signedKey 27 < rv.signedKey kind.toNat ↔ 27 < kind.toNat by
      rcases valid with rfl | rfl | rfl | rfl <;> decide]
    split <;> exact .tail _ _ _ _
  have kept : Frame domain v t pc m := by
    unfold t startSequence
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have tag : t 18 = kind.toNat := op
  have live := kept.put 14 kind.toNat (by decide)
  by_cases upper : 27 < kind.toNat
  · rw [if_pos upper] at first
    have two : kind = 0x1c ∨ kind = 0x1d := by
      rcases valid with rfl | rfl | h | h
      · contradiction
      · contradiction
      · exact .inl h
      exact .inr h
    have time := code.time rv t
    dsimp only at time
    rw [tag] at time
    rcases two with rfl | rfl
    · rw [if_pos (by decide)] at time
      exact code.runTime image (first.then_tail image (by decide) time) live input ptr value rfl
    rw [if_neg (by decide)] at time
    have interval := code.intervals rv (put t 14 28)
    dsimp only at interval
    rw [if_neg (show ¬(put t 14 28 18 ≠ rv.plus 0 29) from fun h => h tag)] at interval
    exact code.runRelative layout image
      ((first.then_tail image (by decide) time).then_tail image (by decide) interval)
      ((kept.put 14 _ (by decide)).put 14 _ (by decide)) input ptr value rfl op (.inr rfl)
  rw [if_neg upper] at first
  have two : kind = 0x11 ∨ kind = 0x12 := by
    rcases valid with h | h | rfl | rfl
    · exact .inl h
    · exact .inr h
    all_goals contradiction
  have height := code.height rv t
  dsimp only at height
  rw [tag] at height
  rcases two with rfl | rfl
  · rw [if_pos (by decide)] at height
    exact code.runHeight layout image (first.then_tail image (by decide) height) live input ptr value rfl
  rw [if_neg (by decide)] at height
  have blocks := code.blocks rv (put t 14 17)
  dsimp only at blocks
  rw [if_pos (show put t 14 17 18 = rv.plus 0 18 from tag)] at blocks
  exact code.runRelative layout image
    ((first.then_tail image (by decide) height).then_tail image (by decide) blocks)
    ((kept.put 14 _ (by decide)).put 14 _ (by decide)) input ptr value rfl op (.inl rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
