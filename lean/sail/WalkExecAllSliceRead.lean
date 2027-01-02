import WalkExecAllSliceEntry
import WalkExecAllLiteralMemory
import ExecSliceDecodeCompact
import ExecSliceCharge

/-! Read exactly the operand prefix proved by the scanner. The two
  call sites supply different reader positions but share the slice
  stack, live ordinal and machine budget. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc off start : Nat}
  {b kind : UInt8} {f : ReleaseSliceFields.Fields} {form : ReleaseSliceFields.Form}
  {work : Work} {calls : UInt32} {args raw rest xs : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem SliceCaller.machineData
    (caller : SliceCaller e t pc b m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (budget : ExecBudget e.v m work calls) :
    PolicyOp.VerifyMachine e.domain t m work := by
  have := caller.sp
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := caller.machine
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [caller.machine]; exact budget.spent, by rw [caller.machine]; exact budget.balance⟩
  rw [caller.machine, budget.pool]
  unfold poolBase
  omega

theorem SliceEntry.read
    (initial : SliceEntry e k start b form raw rest s t pc slice m work calls)
    (code : SliceOp.EntryCode (loadLinked e.text 0) slice take)
    (fields : SliceOp.DecodeCode (loadLinked e.text 0) slice)
    (leaf : Link.Leaf e.text take rsTakeBytes)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (nonnull : e.caller 11 ≠ 0)
    (size : raw.length = SliceOp.spanSize form raw)
    (decoded : SliceOp.decodeWire form raw = some f) :
    ∃ n u a, PolicyRead e.v a m ∧ readLE a 8 (e.v 2+10104) = start+raw.length ∧
      SliceOp.Tracked e.domain t u pc a ∧ SliceOp.Decoded u f ∧
      SliceOp.ChargeCode.Tag e.domain t a (raw.headD 0) ∧
      Link.AtPC e.text e.domain s n (slice+142) u a := by
  have sp := initial.caller.sp
  have rd := initial.caller.reader
  have := space.room
  have stack : SliceOp.Stack e.domain t pc := by
    refine ⟨initial.fits, initial.link, by omega, ?_⟩
    intro i lo hi
    unfold SliceOp.bottom at lo hi
    by_cases low : i < e.v 2-4016
    · exact space.mapped i (by omega) (by omega)
    exact entry.stack i (by omega) (by omega)
  have := stack.top
  have := space.wire
  have endPos := initial.state.driver.bounds.2
  simp only [Scope.reader] at endPos
  obtain ⟨_, hit⟩ := initial.hit
  obtain ⟨a, _, _, ptr, same, input, live, one, mode, borrowed, next⟩ :=
    code.run leaf hit stack initial.tag (by omega) initial.header (by omega)
      initial.wire (by omega) initial.input (by omega) size
  obtain ⟨n, u, active, spec, done⟩ := fields.wire leaf.toImage next live one mode borrowed decoded
  have positive : 0 < SliceOp.spanSize form raw := by
    unfold SliceOp.spanSize
    split <;> cases form <;> simp [ReleaseSliceFields.size]
  have first : raw[0]? = some (raw.headD 0) := by
    cases raw with
    | nil => simp at size; omega
    | cons x xs => rfl
  have tag : SliceOp.ChargeCode.Tag e.domain t a (raw.headD 0) := by
    have := borrowed.fits
    refine ⟨fun i lo hi => initial.header i lo (by omega), ?_, ?_, ?_⟩
    · rw [borrowed.pointer]
      exact fun i lo hi => borrowed.mapped i lo (by omega)
    · rw [borrowed.pointer]; omega
    rw [borrowed.pointer]
    exact borrowed.bytes 0 positive _ first
  refine ⟨n, u, a, fun i area pos => same i (by omega) (by omega), ?_, active, spec, tag, done⟩
  have position := input.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega, List.length_append] at position
  exact position.trans (by omega)

theorem policyOrdinal (same : PolicyRead e.v a m)
    (entry : DequeCaller e.domain e.v e.caller e.pc) :
    currentOrdinal e.v a = currentOrdinal e.v m := by
  have keep (n : Nat) : readLE a 1 (e.v 10+n) = readLE m 1 (e.v 10+n) :=
    read_same _ _ (fun i lo _ => same.field entry i (by omega))
  rw [currentOrdinal, currentOrdinal, keep, keep]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
