import WalkExecAllControl

/-! REPEAT charges for the body once and saves both ranges. Each
  visit starts with the original bytes and the current operand state. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {e : Main} {k parent : Scope} {pos j cursor stop i : Nat} {wire tail body rest : Bytes}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader : Nat} {last sel : UInt8}

variable {data : Payload}
  (ctrl : Control e data)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)


private theorem payLoop {x : Prefix} (model : MeteredEffects effects)
    (fits : x.width.toNat ≤ x.rest.length) (positive : x.width.toNat ≠ 0) :
    loopAction effects (x.rest.take x.width.toNat) st =
      meteredCost (VM.units x.width.toNat+1) 1 st := by
  rw [VM.units]
  simp only [loopAction, List.length_take, Nat.min_eq_left fits,
    model.debit, ReleaseMachine.debit, meteredCost]
  split
  · simp only [Option.map_some, bind, Option.bind_some, guard, Nat.pos_of_ne_zero positive,
      ↓reduceIte, pure, model.dispatch]
    split
    · split
      · simp [Nat.sub_sub, Nat.add_comm 1]
      omega
    split
    · omega
    rfl
  split
  · omega
  rfl

include ctrl code

theorem Control.loop {x : Prefix} (model : MeteredEffects effects)
    (room : k.depth.loops < RoutineDepth.repeatLimit) (read : readLoop tail = some x)
    (live : e.live (invariant e data) k pos (0x50::tail) st s) :
    let body := x.rest.take x.width.toNat
    let rest := x.rest.drop x.width.toNat
    Run (e.model (invariant e data) effects defs) s (loopAction effects body st)
      (e.live (invariant e data) (k.visit (pos+3) x.last body rest 0) (pos+3) body) := by
  obtain ⟨a, work, calls, cursor, h, safe, values⟩ := live
  have running := h.walk.inside (by rw [h.head]; simp)
  rw [(Scope.limits h.root).2] at room
  intro body rest
  by_cases empty : x.width.toNat = 0
  · have fail : loopAction effects body st = none := by
      simp [loopAction, body, empty, guard, failure]
    rw [fail]
    apply Link.ThroughMemory.done
    apply h.reject
    have start := running.1.repeatStart code.headers code.enter code.driver code.finish
      ctrl.entry h.walk.2 h.head
    split at start
    · exact start
    rw [read] at start
    dsimp only at start
    rwa [if_pos (.inl empty)] at start
  have fits := (readLoop.some read).2
  have run := running.repeatStart code ctrl.entry room h.head read empty
  rw [ChargedRun, h.balance] at run
  rw [payLoop model fits empty, meteredCost]
  split
  · rename_i paid
    rw [if_pos paid] at run
    obtain ⟨z, writes, after⟩ := run
    obtain ⟨inside, suffix, valid⟩ := h.walk.1.2.driver.repeatSlices h.head read
    obtain ⟨saved, child, _, back⟩ := k.loop e.activation e.dir pos 0 read
    let visit := k.visit (pos+3) x.last body rest 0
    have backing : visit.backed e := by
      have len : body.length = x.width.toNat := by simp [body, Nat.min_eq_left fits]
      refine ⟨safe, ?_, ?_, by rw [len]; omega, by rw [len]; exact x.width.toNat_lt⟩
      · unfold Main.suffix
        rw [back]
        exact ⟨valid, suffix⟩
      have span : e.suffix visit (pos+3) body := by
        unfold Main.suffix
        rw [child]
        exact ⟨after.1.2.driver.bounds, inside⟩
      exact ⟨span.1, span.2⟩
    exact .done (ctrl.advance (ticks := 1) (parent := visit) (j := pos+3) (rest := body)
      h values writes paid (by
          rw [saved, child]
          exact after.cursorDeeper (fun f hf => Nat.lt_succ_of_le (Scope.deep h.root f hf))) h.root backing
      (by rw [child]; exact inside) (.cons _ _ _ _))
  · rename_i short
    rw [if_neg short] at run
    exact Link.ThroughMemory.done (h.reject run)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
