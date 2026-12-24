import WalkExecMeteredCost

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

theorem MeteredRange.range (ops : MeteredRange depth bs cost ticks)
    (model : MeteredEffects e) (definition : Option Nat) (d : ReleaseControl.Depth)
    (ords : List Nat) (ifs : Nat) (room : bs.length ≤ fuel) (clean : st.code = []) :
    ReleaseReplay.range dir definition e call fuel pos d bs ords ifs st =
      meteredCost cost ticks st := by
  induction ops generalizing d pos fuel ords st with
  | nil => simp [ReleaseReplay.range, meteredCost]
  | pair kind _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, kind.frame]
      simp only [bind, Option.bind_some, model.pair kind ords ifs clean, Option.map_eq_bind,
        Option.bind_assoc, Function.comp_def]
      apply meteredCost.bind clean
      intro u h
      exact ih d ords (by simp only [List.length_cons] at room; omega) h
  | @loop depth cost ticks rest more bs x roomDepth parsed positive _ _ body tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, model.loop ords ifs fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply meteredCost.bind clean
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      have suffix : (x.rest.drop x.width.toNat).length ≤ fuel := by
        rw [List.length_drop]; omega
      rw [meteredCost.fold (cost := cost) (ticks := ticks) _ h
        (fun v ord hv => body _ (ord::ords) inner hv), List.length_range]
      exact meteredCost.bind h (fun v hv => tail d ords suffix hv)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
