import WalkExecAllLiteralMemory
import WalkExecAllWriteCall
import WalkExecVerifySource

/-! Plain constants enter policy with the length prefix unread.
  Follow either rejection through cleanup or the charged call to
  rs_write_value, with a continuation for either return value. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos policy compact take reader operand source writer cell : Nat}
  {l : BatchId.Site} {b : UInt8} {args rest xs : Bytes}
  {s : Cpu} {w : Registers} {z : RAM} {work : Work} {calls : UInt32}

private theorem literalStatus {ok : Bool} {v t caller : Registers} {m a : RAM}
    {domain : Nat → Prop} {pc site owner addr start : Nat} {text bytes : List Nat}
    (frame : WalkCaller domain v w t caller pc m site owner)
    (code : EffectCode text bytes addr start policy) (saved : WalkSpills v a m)
    (answer : PolicyOp.Answer text domain s t (start+417) a ok) :
    AtStatus text domain s v caller pc a site owner (stepStatus ok.toNat) := by
  obtain ⟨_, u, kept, result, hit⟩ := answer
  rw [← result]
  exact (frame.keep saved).policyReturn code code.literalBack kept hit

theorem ConstantEntry.plain
    (input : ConstantEntry e policy k pos b rest s w z work calls args)
    (linked : PolicyOp.Const.Linked e.text e.bytes e.addr policy compact take)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (nonnull : e.caller 11 ≠ 0)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : b.toNat / 16 = 2) (plain : args.head? ≠ some 255)
    (read : VM.readCompact (args ++ rest) = some (xs.length,xs ++ rest)) :
    if 520 < xs.length ∨ work.remaining.toNat < VM.units xs.length then
      FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner
    else
      ∃ a u p, ReadStep e.v a z ∧
        ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
          e.addr e.bytes (bodyCost work (VM.units xs.length)) calls
          (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack ∧
        WriteCall e s u a writer (policy+760) (b.toNat%16) p xs ∧ u 2+752 = e.v 2 ∧
        (e.caller 11 ≤ p ∧ p+xs.length ≤ e.caller 11+e.program.length) ∧
        WriteReturn e u a (policy+760) := by
  cases input with
  | special kind => omega
  | @literal tag tail fuel t _ _ saved call state inputs hit =>
    have stack := space.stack entry saved call
    have machine := call.verifyMachine entry saved state.budget
    have := machine.above
    have := inputs.rom
    have target := call.machine.trans saved.call.machine
    have sp := call.top.trans saved.args.sp
    have := state.outside.2
    have := state.driver.data.bytes.range
    have bound := state.driver.bounds.2
    simp only [Scope.reader] at bound
    rw [List.cons_append] at read
    have result := linked.run move.move.entry move.move.handler hit stack call.kind machine
      inputs.header inputs.above inputs.below inputs.wire inputs.input (by omega) (by omega)
      inputs.apart (by omega) state.rom.toRodata (by omega) read
    obtain ⟨checked, changed, spills, charged⟩ :=
      literalMemory (args := tag::tail) (rest := rest) (xs := xs) saved call state entry origin space
    split
    · rename_i bad
      rw [if_pos bad] at result
      have status := literalStatus saved control.effect checked.spills result
      exact ⟨_, checked.range, (status.failed control.finish.status control.finish.image
        (by decide) (by decide)).free control.finish.status control.finish.exit control.finish.image⟩
    rename_i ok
    rw [if_neg ok] at result
    obtain ⟨_, u, arg, entered⟩ := result
    have := stack.top
    have := arg.sp
    refine ⟨_, _, _, changed, charged, ⟨?_, arg.link, arg.machine.trans target,
      arg.dest.trans call.dst, arg.ptr, arg.len, arg.value, _, entered⟩, by omega, ?_, ?_⟩
    · intro i
      by_cases physical : 0 < i ∧ i < 32
      · obtain ⟨_, _, ready, _⟩ := entered
        obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
        change word.toNat = u (i-1+1) at eq
        rw [Nat.sub_add_cancel physical.1] at eq
        rw [← eq]
        exact word.isLt
      have quiet : volatile i = false := by simp [volatile]; omega
      have outside : i ∉ PolicyOp.slots.map Prod.fst := by simp [PolicyOp.slots]; omega
      rw [arg.fixed i quiet (by omega) outside]
      exact stack.fits i
    · obtain ⟨_, _, wire⟩ := Wire.compact_prefix _ _ _ read
      have length := congrArg List.length wire
      unfold PolicyOp.Const.payload
      simp only [List.length_append, List.length_cons] at length bound ⊢
      omega
    intro back r ok result same low
    obtain ⟨_, _, kept, value, next⟩ := result
    apply literalStatus (saved.keep spills) control.effect same
    exact move.move.handler.finish move.move.entry.toLayout move.image next
      (arg.toFrame.keep kept (fun i lo hi => low i (by omega) (by omega))) value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
