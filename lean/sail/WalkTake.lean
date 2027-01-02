import WalkOperandSwitch

/-! The tail shared by packed operand and policy skips calls rs_take
  with NULL output, then checks the returned boolean as an Outcome. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure TailTake (text : List Nat) (start take : Nat) : Prop where
  exit_ : ScanExit text start
  leaf : Link.Leaf text take rsTakeBytes
  null : ∀ op w, runSegment (loadLinked text 0) op 3 (start+467) w =
    runSegment (loadLinked text 0) op 2 (start+468) (put w 12 (op.plus 0 0))
  call : Replay.callTarget (loadLinked text 0) (start+468) = some (address take)
  back : ∀ w, runSegment (loadLinked text 0) rv 1 (start+470) w =
    .tail (address (start+144)) w

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8}

theorem Outside.advance (same : Outside v a m) :
    Outside v (OperandReader.advance (v 12) len bs k a) m := by
  intro i stack cursor
  exact (store_outside _ _ _ _ _ cursor).trans (same i stack cursor)

theorem Frame.advance (frame : Frame domain v pc w m) (h : Caller domain v pc p len)
    (abi : Preserved w t) :
    Frame domain v pc t (OperandReader.advance (v 12) len bs k m) := by
  have := h.reader
  have := frame.top
  have := h.room
  exact frame.keep (fun i _ quiet => abi i quiet)
    (fun i lo hi => store_outside _ _ _ _ _ (by omega))

theorem fixed_span (k : Nat) (bs : List UInt8) :
    Wire.fixed k bs =
      if k ≤ bs.length then some (.op (bs.take k) (bs.drop k)) else none := by
  by_cases ok : k ≤ bs.length
  · simp [Wire.fixed, Wire.span, Nat.min_eq_left ok, ok]
  simp [Wire.fixed, Wire.span, Nat.min_eq_right (show bs.length ≤ k by omega),
    show bs.length ≠ k by omega, ok]

theorem TailTake.run (code : TailTake text start take)
    (hit : Link.AtPC text domain s fuel (start+467) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 10 = v 12) (width : w 11 = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k bs) := by
  have setup := code.null rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail code.leaf.toImage (by decide) setup
  have args := (frame.write 12 (rv.plus 0 0) (by decide)).write 1 (address (start+470)) (by decide)
  obtain ⟨t, abi, out⟩ := operand_skip code.leaf first (pc := start+470) rfl rd width rfl h.header input
  rw [fixed_span]
  by_cases ok : k ≤ bs.length
  · rw [if_pos ok] at out ⊢
    obtain ⟨one, back, rest⟩ := out
    have status := code.exit_.packed (back.then_tail code.leaf.toImage (by decide) (code.back _)) (args.advance h abi)
    rw [one] at status
    exact ⟨_, same.advance, status, rest⟩
  rw [if_neg ok] at out ⊢
  obtain ⟨zero, back⟩ := out
  have status := code.exit_.packed (back.then_tail code.leaf.toImage (by decide) (code.back _)) (args.keep (fun i _ q => abi i q) (fun _ _ _ => rfl))
  rw [zero] at status
  exact ⟨_, same, status⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
