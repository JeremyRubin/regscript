import WalkExecArgLoop

/-! Start at the visitor's positive arity branch. Recover the first
  register index from the linked instruction and the remaining
  count from the same descriptor byte that the loop reloads. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}

theorem Writer.startLiterals (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (code : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (args : Batch.Arguments text domain s l w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughMoves text domain
      (ArgPost text domain l v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s := by
  obtain ⟨t, active, location, _, step⟩ := args
  rw [if_neg positive] at step
  have iter : Batch.Iteration text domain s l w backPC (poolBase v) (row v id.toNat)
      (fuel+4) arity.toNat arity t m := by
    refine ⟨active, location, by rw [step.1, Nat.zero_add], state.selection.inputs, ?_⟩
    rw [if_neg positive]
    exact step.2
  have run := visit.literals entry space state code ops iter read model limit capacity
  rw [step.1] at run
  exact run

theorem AtArguments.literals
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id arity)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width (caller 11+cur.first) cur.len)
    (fields : RegisterFields v m workspace width) (selection : Selection v m id arity)
    (balance : st.remaining = work.remaining.toNat)
    (view : RegisterView v m workspace width st.registers)
    (code : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (read : readArgs banks.length arity.toNat (cur.rest program) =
      some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    ∃ w t, WalkCaller domain v w t caller pc m site owner ∧ DirectCall v (callee start t) start b ∧
      Link.ThroughMoves text domain
        (ArgPost text domain l v (callee start t) (start+367) m workspace width
          (caller 11+cur.first) cur.len id arity work calls 0 rest
          (loadArgs effects banks (values.map Arg.literal) 0 st)) s := by
  obtain ⟨state, _, w, t, _, saved, call, first⟩ := args
  have input := call.toVisitor.operands entry call.writer.low state.driver
  exact ⟨w, t, saved, call, call.writer.startLiterals entry space
    ⟨⟨fields, selection, state.budget, input⟩, balance, view⟩
    code ops first read model positive limit capacity⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
