import WalkExecVerifyReplay

/-! Replay the byte ranges independently with the release interpreter.
  Its list fold and the linked visit counter agree on both success
  and exhaustion, at every admissible nesting depth. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {program stream bs : Bytes} {work : CSource.Charge.Work}
  {dir : ReleaseControl.Directory} {x : Prefix} {b arg : UInt8}
  {st : ReleaseMachine.State} {depth cost ticks rest more pos fuel : Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem MeteredRange.range {ords : List Nat} {answers : Tests}
    (ops : MeteredRange answers ords depth bs cost ticks)
    (model : MeteredEffects e) (definition : Option Nat) (d : ReleaseControl.Depth)
    (room : bs.length ≤ fuel) (data : MeteredState answers st) :
    ReleaseReplay.range dir definition e call fuel pos d bs ords depth st =
      meteredCost cost ticks st := by
  induction ops generalizing d pos fuel st with
  | nil => simp [ReleaseReplay.range, meteredCost]
  | @pair ords depth _ _ _ _ _ kind _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, kind.frame]
      simp only [bind, Option.bind_some, model.pair kind ords depth data.clean, Option.map_eq_bind,
        Option.bind_assoc, Function.comp_def]
      apply meteredCost.bind data
      intro u h
      exact ih d (by simp only [List.length_cons] at room; omega) h
  | @verify ords depth cost ticks fee sel bs paid _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, verifyFrame]
      simp only [bind, Option.bind_some, model.verify ords depth data.clean,
        data.agrees.verify paid, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      exact meteredCost.bind data fun _ h => tail d (by simp only [List.length_cons] at room; omega) h
  | @loop ords depth rest more bs x fees dispatches roomDepth parsed positive _ _ body tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, model.loop ords depth fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply meteredCost.bind data
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      have suffix : (x.rest.drop x.width.toNat).length ≤ fuel := by
        rw [List.length_drop]; omega
      rw [meteredCost.fold (fees := fees) (dispatches := dispatches) _ h
        (fun v ord mem hv => body ord (Nat.le_of_lt_succ (List.mem_range.mp mem)) _ inner hv),
        List.range_eq_range']
      exact meteredCost.bind h (fun v hv => tail d suffix hv)
  | @branch ords depth cost ticks rest more sel bs x yes roomDepth read selected _ _ arm tail =>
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
      rw [ReleaseReplay.range, read.frame]
      simp only [bind, Option.bind_some, model.branch ords depth (data.agrees.branch selected),
        Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      apply meteredCost.bind data
      intro u h
      cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte] at arm inner ⊢ <;>
        rw [arm _ inner h] <;> exact meteredCost.bind h (fun v hv => tail d suffix hv)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
