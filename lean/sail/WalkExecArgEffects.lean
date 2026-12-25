import WalkExecRegisterParse
import RegScript.ReleaseMachine

/-! Literal loads consult only debit and write. Expose those two
  projections so the standalone Sail proof can specialize to the
  release interpreter without importing all opcode implementations. -/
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

structure LiteralEffects (effects : ReleaseBatch.Effects ReleaseMachine.State) : Prop where
  debit : ∀ n s, effects.debit n s = (ReleaseMachine.debit n s).map Prod.snd
  write : ∀ i v s, effects.write i v s = (ReleaseMachine.write i v s).map Prod.snd

def loadedLiteral (st : ReleaseMachine.State) (index : Nat) (value : Bytes) :=
  {st with
    registers := fun r => if r.val = index then value else st.registers r
    remaining := st.remaining - (VM.units value.length+1)}

theorem LiteralEffects.load (h : LiteralEffects effects)
    (balance : st.remaining = work.remaining.toNat)
    (small : index < 15) (bound : value.length ≤ 520) :
    ReleaseBatch.load effects banks index st (.literal value) =
      if VM.units value.length ≥ work.remaining.toNat then none
      else some (loadedLiteral st index value) := by
  have write (q : ReleaseMachine.State) :
      effects.write index value q = some {q with
        registers := fun r => if r.val = index then value else q.registers r} := by
    rw [h.write, ReleaseMachine.write, if_neg (by omega)]
    simp only [guard, if_pos (And.intro small bound)]
    rfl
  have debit : effects.debit (1+(value.length+7)/8) st =
      if VM.units value.length ≥ work.remaining.toNat then none
      else some {st with remaining := st.remaining - (VM.units value.length+1)} := by
    rw [h.debit, ReleaseMachine.debit, Nat.add_comm 1]
    unfold VM.units
    split <;> split <;> first | rfl | omega
  simp only [ReleaseBatch.load, Option.bind_some, bind, debit]
  split <;> first | rfl | exact write _

theorem loadedLiteral.balance (balance : st.remaining = work.remaining.toNat)
    (paid : VM.units value.length < work.remaining.toNat) :
    (loadedLiteral st index value).remaining = (Batch.valueCost work value.length).remaining.toNat := by
  let amount := VM.units value.length+1
  have := work.remaining.toNat_lt
  have cast : amount.toUInt32.toNat = amount :=
    UInt32.toNat_ofNat_of_lt' (by change amount < 2^32; unfold amount; omega)
  have fits : amount.toUInt32 ≤ work.remaining := by
    rw [UInt32.le_iff_toNat_le, cast]
    exact paid
  change st.remaining - amount = (work.remaining - amount.toUInt32).toNat
  rw [balance, UInt32.toNat_sub_of_le _ _ fits, cast]

theorem valueCost.total :
    (Batch.valueCost work n).spent + (Batch.valueCost work n).remaining =
      work.spent + work.remaining := by
  unfold Batch.valueCost bodyCost
  simp only
  rw [UInt32.add_assoc, UInt32.add_comm _ (work.remaining - _), UInt32.sub_add_cancel]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
