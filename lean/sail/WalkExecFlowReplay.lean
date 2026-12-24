import WalkExecFlowReplayFold

/-! Replay MOVE and control flow directly on the declared byte ranges.
  A selected arm or loop body may update any resident registers.
  Rejection skips all remaining visits and the enclosing continuation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {width depth pos fuel : Nat} {bs : Bytes} {ids : List Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}
  {out : Option FlowResult} {st : ReleaseMachine.State}
  {dir : ReleaseControl.Directory} {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem Flow.range (ops : Flow width banks ids depth file bs out)
    (model : MeteredEffects e) (effect : CopyEffects e)
    (definition : Option Nat) (d : ReleaseControl.Depth)
    (room : bs.length ≤ fuel) (data : FlowReplayState banks file st) :
    ReleaseReplay.range dir definition e call fuel pos d bs ids depth st = flowCost out st := by
  induction ops generalizing d pos fuel st with
  | metered pay =>
    rw [pay.range model definition d room data.exactReads.metered]
    simp [flowCost, ← data.regs]
  | rejected bad => exact bad.range model definition d room data.exactReads
  | @pair ids depth _ _ _ _ _ kind _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, kind.frame]
      simp only [bind, Option.bind_some, model.pair kind ids depth data.clean, Option.map_eq_bind,
        Option.bind_assoc, Function.comp_def]
      exact data.bind fun _ h => tail d (by simp only [List.length_cons] at room; omega) h
  | @verify ids depth _ _ _ _ _ paid _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, verifyFrame]
      simp only [bind, Option.bind_some, model.verify ids depth data.clean,
        data.exactReads.metered.agrees.verify paid, Option.map_eq_bind, Option.bind_assoc,
        Function.comp_def]
      exact data.bind fun _ h => tail d (by simp only [List.length_cons] at room; omega) h
  | @copy ids depth file b sel xs _ out family dst value _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [← data.regs] at value
      rw [model.copyRange effect family dst value _ _ _ _ _ _ data.clean, data.regs]
      exact (data.write (copyFile file b xs)).bind (out := out) fun _ h =>
        tail d (by simp only [List.length_cons] at room; omega) h
  | missing family dst absent =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [← data.regs, ← data.bank] at absent
      exact model.copyFailed effect family dst _ _ _ _ _ _ _ absent data.clean
  | @branch ids depth _ _ _ x yes next cost ticks out _ read selected _ _ arm tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have size := read.suffix.length_le
      simp only [List.length_cons] at room
      have inner : (x.arm yes).length ≤ fuel := by
        cases yes <;> simp [BranchPrefix.arm] <;> omega
      have suffix : x.tail.length ≤ fuel := by
        simp only [BranchPrefix.tail, List.length_drop]
        omega
      rw [ReleaseReplay.range, read.frame, ← flowCharge.add]
      simp only [bind, Option.bind_some,
        model.branch ids depth (data.exactReads.metered.agrees.branch selected),
        Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      apply data.bind
      intro u h
      cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte] at arm inner ⊢ <;>
        rw [arm _ inner h] <;>
        exact (h.write next).bind (out := out) fun _ hv => tail d suffix hv
  | @branchStopped ids depth _ _ _ x yes _ read selected _ arm =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have size := read.suffix.length_le
      simp only [List.length_cons] at room
      have inner : (x.arm yes).length ≤ fuel := by
        cases yes <;> simp [BranchPrefix.arm] <;> omega
      rw [ReleaseReplay.range, read.frame]
      simp only [bind, Option.bind_some,
        model.branch ids depth (data.exactReads.metered.agrees.branch selected),
        Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      apply data.bind (out := none)
      intro u h
      cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte] at arm inner ⊢ <;>
        rw [arm _ inner h] <;> rfl
  | @loop ids depth _ x files fees dispatches out _ parsed positive _ _ body tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some,
        ← flowCharge.add]
      simp only [bind, Option.bind_some, model.loop ids depth fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply data.bind
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      have suffix : (x.rest.drop x.width.toNat).length ≤ fuel := by
        rw [List.length_drop]; omega
      rw [flowCost.fold (fees := fees) (dispatches := dispatches) h
        (fun i le v hv => body i (Nat.le_of_lt_succ le) _ inner hv)]
      exact (h.write (files (x.last.toNat+1))).bind (out := out) fun _ hv => tail d suffix hv
  | @loopStopped ids depth _ x bad files fees dispatches _ parsed positive bound _ _ body stop =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, model.loop ids depth fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply data.bind (out := none)
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      rw [flowCost.stop (fees := fees) (dispatches := dispatches) bound h
        (fun i le v hv => body i le _ inner hv) (fun v hv => stop _ inner hv)]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
