import WalkExecAllReductionFields
import WalkExecAllReductionWrite
import ExecReductionLoop

/-! Match the RAM table dispatch and the RV64 loop to the very same
  mode selected by the interpreter. The fold bound makes truncation
  to the uint32_t result exact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {l r flags : UInt8} {total p i : Nat} {ys : Bytes}

open ReleaseReduction

structure ReductionCode (e : Main) (sites : BaseSites) (writer : Nat) : Prop where
  reads : BaseOp.ReductionRead (loadLinked e.text 0) sites.base sites.byte sites.source
  table : ∀ {mem}, Link.Rodata e.domain e.addr e.bytes mem →
    BaseOp.ReductionTable e.domain mem sites.base
  loops : BaseOp.ReductionLoop.Code (loadLinked e.text 0) sites.base
  output : BaseOp.ReductionWrite (loadLinked e.text 0) sites.base
  store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.computeReduction
    (code : ReductionCode e sites writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+407) u m)
    (active : BaseOp.ByteCaller e.domain t u (e.start+273) m)
    (bits : u 10 = flags.toNat) (valid : flags.toNat / 8 % 16 < 6)
    (selector : readLE m 1 (BaseOp.base t+1559) = r.toNat)
    (saved : readLE m 1 (BaseOp.base t+1558) = flags.toNat)
    (left : BaseSpan e t m 8 p xs)
    (second : readLE m 8 (BaseOp.base t+1560) = i)
    (right : if flags.toNat < 128 then i = 0
      else i ≠ 0 ∧ SourceOp.Borrow e.domain m i ys ∧ ys.length = xs.length) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((reductionOutput r flags xs ys).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  have go := code.reads.dispatch handler.links.code handler.links.entry.toLayout image hit active
    mapped (code.table ready.state.rom.toRodata) bits left.pointer left.size second selector
  rw [if_pos valid] at go
  obtain ⟨_, _, held, flag, rhs, pivot, lhs, len, next⟩ := go
  obtain ⟨mode, tag, addr⟩ := reductionMode valid
  rw [addr] at next
  let other := if flags.toNat < 128 then List.replicate xs.length r else ys
  have same : other.length = xs.length := by
    unfold other
    split
    · exact List.length_replicate
    rename_i vector
    rw [if_neg vector] at right
    exact right.2.2
  have reduced : reduce mode xs other = some ((xs.zip other).foldl (ReleaseReduction.step mode) 0) := by
    simp [reduce, left.small, same, guard]
  have bound := (bounded reduced).2
  have data := code.loops.run (ys := other) image next held flag mapped saved
    lhs rhs len left.borrow left.stack
    (by
      by_cases scalar : flags.toNat < 128
      · rw [if_pos scalar] at right
        exact .inl ⟨r, right, if_pos scalar, pivot⟩
      rw [if_neg scalar] at right
      exact .inr ⟨right.1, by unfold other; rw [if_neg scalar]; exact right.2.1, same⟩) left.small
  apply Link.ThroughMemory.bind data
  rintro back ⟨mem, sameRAM, _, _, live, reg, value, done⟩
  have := active.stack.top
  have := abi.sp
  have current := ready.scratch (z := mem) handler.ctrl.entry handler.space handler.arena
    handler.origin (fun j area => sameRAM j (by omega))
  have restored := caller.keep (a := mem) (fun j area => sameRAM j (by omega))
  rw [reductionOutput, tag]
  simp only [Option.bind_eq_bind, Option.bind_some, ← show other =
    (if flags.toNat < 128 then List.replicate xs.length r else ys) from rfl, reduced]
  exact handler.writeReduction code.output code.store write current restored abi mapped done live
    value reg bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
