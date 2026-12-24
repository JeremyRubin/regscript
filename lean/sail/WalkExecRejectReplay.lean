import WalkExecRejectCost

/-! Replay the first failing condition on the release interpreter
  with arbitrary starting work and sufficient byte recursion fuel. -/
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
  {answers : Tests}

theorem RejectedRange.range {ords : List Nat}
    (ops : RejectedRange answers ords depth bs)
    (model : MeteredEffects e) (definition : Option Nat) (d : ReleaseControl.Depth)
    (room : bs.length ≤ fuel) (data : ExactState answers st) :
    ReleaseReplay.range dir definition e call fuel pos d bs ords depth st = none := by
  induction ops generalizing d pos fuel st with
  | @invalid ords depth sel bs x _ read missing =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have denied := model.sourceIf (dir := dir) (definition := definition) (invoke := call)
        (st := st) (sel := sel) ords depth pos read
      have failed : condition st ords sel = none := by
        change testSource st.registers st.banks sel ords.head? = none
        rw [← data.exactReads] at missing
        exact missing
      rw [read.frame, Option.bind_some, failed, Option.map_none, ite_self] at denied
      rw [ReleaseReplay.range, read.frame]
      simp only [bind, Option.bind_some, denied, Option.bind_none]
  | @verifyFailed ords depth sel bs failed =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [← data.exactReads] at failed
      change verifyCost (SourceOp.value st.registers st.banks ords.head? sel) = none at failed
      rw [ReleaseReplay.range, verifyFrame]
      simp only [bind, Option.bind_some, model.verify ords depth data.clean, failed, Option.bind_none]
  | @verifyTail ords depth fee sel bs paid _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, verifyFrame]
      simp only [bind, Option.bind_some, model.verify ords depth data.clean,
        data.metered.agrees.verify paid, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      exact meteredCost.reject data fun _ h => tail d (by simp only [List.length_cons] at room; omega) h
  | @pair ords depth _ _ _ kind _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, kind.frame]
      simp only [bind, Option.bind_some, model.pair kind ords depth data.clean, Option.map_eq_bind,
        Option.bind_assoc, Function.comp_def]
      exact meteredCost.reject data fun u h => ih d (by simp only [List.length_cons] at room; omega) h
  | @arm ords depth sel bs x yes _ read selected _ arm =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have size := read.suffix.length_le
      simp only [List.length_cons] at room
      have inner : (x.arm yes).length ≤ fuel := by
        cases yes <;> simp [BranchPrefix.arm] <;> omega
      rw [ReleaseReplay.range, read.frame]
      simp only [bind, Option.bind_some, model.branch ords depth (data.metered.agrees.branch selected),
        Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      apply meteredCost.reject data
      intro u h
      cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte] at arm inner ⊢ <;>
        rw [arm _ inner h, Option.bind_none]
  | @branchTail ords depth cost ticks sel bs x yes _ read selected arm _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have size := read.suffix.length_le
      simp only [List.length_cons] at room
      have inner : (x.arm yes).length ≤ fuel := by
        cases yes <;> simp [BranchPrefix.arm] <;> omega
      rw [ReleaseReplay.range, read.frame]
      simp only [bind, Option.bind_some, model.branch ords depth (data.metered.agrees.branch selected),
        Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
      apply meteredCost.reject data
      intro u h
      have suffix : x.tail.length ≤ fuel := by
        simp only [BranchPrefix.tail, List.length_drop]
        omega
      cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte] at arm inner ⊢ <;>
        rw [arm.range model definition _ inner h.metered] <;>
        exact meteredCost.reject h fun v hv => tail d suffix hv
  | @emptyLoop ords depth bs x parsed empty =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
      split <;> simp [Prefix.frame, empty, guard, failure]
  | @visit ords depth bad bs x fees dispatches _ parsed positive bound body _ stop =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, model.loop ords depth fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply meteredCost.reject data
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      rw [rejectFold (fees := fees) (dispatches := dispatches) bound h
        (fun v i earlier hv => (body i earlier).range model definition _ inner hv)
        (fun v hv => stop _ inner hv), Option.bind_none]
  | @loopTail ords depth bs x fees dispatches _ parsed positive body _ tail =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨input, fits⟩ := readLoop.some parsed
      rw [input, List.length_cons, List.length_cons, List.length_cons] at room
      rw [ReleaseReplay.range, readLoop_release, parsed, Option.map_some, Option.map_some]
      simp only [bind, Option.bind_some, model.loop ords depth fits positive]
      simp only [Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Prefix.frame,
        Option.bind_some]
      apply meteredCost.reject data
      intro u h
      have inner : (x.rest.take x.width.toNat).length ≤ fuel := by
        rw [List.length_take]; omega
      have suffix : (x.rest.drop x.width.toNat).length ≤ fuel := by
        rw [List.length_drop]; omega
      rw [meteredCost.fold (fees := fees) (dispatches := dispatches) _ h.metered
        (fun v ord mem hv => (body ord (Nat.le_of_lt_succ (List.mem_range.mp mem))).range
          model definition _ inner hv)]
      exact meteredCost.reject h fun v hv => tail d suffix hv

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
