import WalkExecAllPolicyWrite
import WalkExecAllByteCall
import ExecPolicyByteRun
import ExecPolicyByteWriter

/-! Link the byte operations to the value writer. The output buffer
  lies entirely within the policy frame, below the walker's spills.
  Its contents may change without invalidating the paid reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge VM.CPolicyBytes

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage pos cursor : Nat} {b l r : UInt8} {kind : Kind}
  {work : Work} {calls : UInt32} {rest xs ys : Bytes} {policy operand source writer cell : Nat}
  {take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.byteWrite
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (VM.CPolicyBytes.args kind l r ++ rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x19188)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (run : PolicyOp.ByteOp.RunCode (loadLinked e.text 0) policy)
    (writerCode : PolicyOp.ByteOp.WriterCode (loadLinked e.text 0) policy)
    (write : ValueWriter e lengths storage effects defs writer)
    (x : xs.length ≤ 520) (y : ys.length ≤ 520) (unary : kind.binary = false → ys = [])
    (ready : ByteReady e k (pos+1+(VM.CPolicyBytes.args kind l r).length) rest s w z
      (Batch.unitCost work) (calls+1) policy b kind xs ys) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pricedWrite (dispatchState st) b (kind.output xs ys) (VM.units (xs.length+ys.length)))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+(VM.CPolicyBytes.args kind l r).length) rest) := by
  obtain ⟨h, t, m, _, _, _, _, saved, call, spills, read, state, active, data,
    first, second, leftSafe, rightSafe, right, hit⟩ := ready
  have result := run.run code.reserve.entry.toLayout code.finish.image hit active data
    first second leftSafe rightSafe right (by omega) call.kind unary
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have fits : (kind.output xs ys).length ≤ 520 := by
    rw [output_length]
    split <;> omega
  rw [pricedWrite, if_pos fits]
  split
  · rename_i enough
    rw [if_neg (by omega)] at result
    have machine := call.machine.trans saved.call.machine
    obtain ⟨kept, changed, charged⟩ := policyMeter
      (next := bodyCost (Batch.unitCost work) (VM.units (xs.length+ys.length)))
      entry machine spills read state
    exact paid.policyWrite (args := VM.CPolicyBytes.args kind l r) (rest := rest)
      origin code entry space move write saved call kept changed charged fits enough
      (result.write writerCode move.move.handler move.image)
  rw [if_pos (by omega)] at result
  exact Link.ThroughMemory.done (paid.policyReject code read
    (saved.packedPolicyStatus code.effect spills result))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
