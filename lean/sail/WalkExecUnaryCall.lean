import WalkExecAllMoveShort
import ExecPolicyUnaryRun

/-! A charged NOT consumes its packed kind and selector. The packed
  TRUTH kind is a success marker and never reaches this call.
  Failed lookups and exhausted balances unwind the walker. On success
  the reader, meter and policy spills are ready for put_bool. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width : Nat}
  {operand source writer cell putBool : Nat} {program bs : Bytes} {b kind sel : UInt8}
  {work : Work} {calls : UInt32} {cur : Suspended} {fs : List Suspended}
  {l : BatchId.Site} {take reader : Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}

theorem Instruction.unaryCall
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (kind::sel::bs))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (dispatch : MoveCode text start byte policy)
    (linked : PolicyOp.Unary.Linked text bytes 0x1b078 policy operand source putBool)
    (move : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (head : cur.rest program = kind::sel::bs)
    (reads : OperandReads text domain v m file banks)
    (family : b.toNat / 16 = 11) (unary : kind = 10) :
    match SourceOp.value file banks (currentOrdinal v m) sel with
    | none => FailedRange text domain s v caller pc m site owner
    | some xs =>
      if work.remaining.toNat < VM.units xs.length then
        FailedRange text domain s v caller pc m site owner
      else
        ∃ a z t, ReadStep v a m ∧
          ExecutionState domain v a (caller 11) program count 0x1b078 bytes
            (bodyCost work (VM.units xs.length)) calls ((cur.afterId program).afterId program) fs ∧
          WalkCaller domain v w t caller pc z site owner ∧
          PackedCall domain w t (site+214) (start+538) b kind z ∧ WalkSpills v a z ∧
          PolicyOp.Unary.AtPut text domain s t (start+538) policy putBool a
            (if kind = 10 then !(ReleaseWords.truth xs) else ReleaseWords.truth xs) := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨z, same, data, selected⟩ := dispatch.readKind step.hit abi input family
    (by unfold poolBase; omega)
  have route : PackedPolicy.target kind = 564 := by
    rw [unary]; decide +kernel
  rw [route] at selected
  obtain ⟨_, t, call, hit⟩ := dispatch.transfer selected abi step.call.execute
  obtain ⟨saved, writes, state, args⟩ := step.afterKind entry space head abi same data
    call.toFrame call.machine call.reader
  have stack := space.stack entry saved call
  have machine := call.verifyMachine entry saved state.budget
  have := stack.top
  have := call.top
  have := step.args.sp
  have := call.reader.trans step.call.reader
  have := machine.above
  have := args.rom
  have := space.rom
  have held : PolicyRead v (PolicyOp.verifyRAM t cur.len (sel::bs) z) z :=
    fun i scratch pos => PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have op : t 12 = 3 ∨ t 12 = 10 := by
    rw [call.kind, unary]; decide
  obtain ⟨a, span, result⟩ := linked.run
    (value := SourceOp.value file banks (currentOrdinal v m) sel)
    move.move.entry move.image hit stack op machine args.header args.above args.below
    args.wire args.input args.apart state.rom.toRodata (by omega) (by
      intro u n invoked next
      have target := invoked.machine.trans (call.machine.trans step.call.machine)
      have scratch : v 2-704 ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [invoked.out]; omega
      have input := state.operandInputs entry move.constants (by omega) held target scratch
      rw [writes.before.ordinal entry] at input
      exact reads (held.range.trans writes.range) target scratch move.select access move.image
        next invoked.args input)
  -- The same register-independent memory updates as VERIFY.
  have := space.room
  have := space.wire
  have clear : PolicySpace domain v (caller 11) program.length 0x1b078 bytes.length :=
    ⟨by omega, fun i lo hi => space.mapped i (by omega) (by omega), by omega, by omega⟩
  let u := put (put t 12 19) 13 0
  have common : EffectCall v u start 19 := by
    refine ⟨?_, call.resume, call.top.trans saved.args.sp, call.machine.trans saved.call.machine,
      call.reader.trans saved.call.reader, rfl, rfl⟩
    intro i
    unfold u put
    split
    · decide
    split
    · decide
    exact call.fits i
  obtain ⟨changed, read⟩ := common.verifyRead entry clear state (Suspended.rest_after head) span
  have reject (failed : PolicyOp.Answer text domain s t (start+538) a false) :
      FailedRange text domain s v caller pc m site owner := by
    have status := saved.verifyStatus code.effect changed.spills failed
    exact ⟨_, changed.range.trans writes.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases value : SourceOp.value file banks (currentOrdinal v m) sel with
  | none =>
    rw [value] at result
    exact reject result
  | some xs =>
    rw [value] at result
    dsimp only at result ⊢
    split
    · next short =>
        rw [if_pos short] at result
        exact reject result
    next enough =>
      rw [if_neg enough] at result
      obtain ⟨change, kept, done⟩ :=
        common.verifyMeter (next := bodyCost work (VM.units xs.length)) entry changed read
      refine ⟨_, z, t, fun i sp pos fee =>
        (change i sp pos fee).trans (writes i (by omega) pos), done, saved, call, kept, ?_⟩
      rw [call.kind, unary] at result
      exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
