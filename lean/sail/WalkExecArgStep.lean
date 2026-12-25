import WalkExecArgEffects

/-! One execution iteration agrees with ReleaseBatch.load. The failure
  branch returns through the visitor before any register write. A
  funded argument restores the loop invariant at the next index. -/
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

structure ArgState (domain : Nat → Prop) (v w : Registers) (m : RAM)
    (workspace width p len : Nat) (id arity : UInt8) (work : Work) (calls : UInt32)
    (bs : Bytes) (st : ReleaseMachine.State) : Prop
    extends ArgMemory domain v w m workspace width p len id arity work calls bs where
  balance : st.remaining = work.remaining.toNat
  view : RegisterView v m workspace width st.registers

def ArgPost (text : List Nat) (domain : Nat → Prop) (l : Site) (v w : Registers)
    (backPC : Nat) (m : RAM) (workspace width p len : Nat) (id arity : UInt8)
    (work : Work) (calls : UInt32) (remaining : Nat) (rest : Bytes)
    (result : Option ReleaseMachine.State) (back : Cpu) :=
  ∃ a, ArgWrites v w workspace width a m ∧
    match result with
    | none => Batch.CallResult text domain back w backPC a false
    | some st => ∃ next : Work, ∃ fuel t, next.spent + next.remaining = work.spent + work.remaining ∧
        ArgState domain v w a workspace width p len id arity next calls rest st ∧
        Batch.Iteration text domain back l w backPC (poolBase v) (row v id.toNat)
          fuel remaining arity t a

theorem Writer.stepLiteral (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (code : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (iter : Batch.Iteration text domain s l w backPC (poolBase v) (row v id.toNat)
      fuel (remaining+1) arity t m)
    (read : readArg banks.length bs = some (.literal value, rest))
    (model : LiteralEffects effects) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ value.length ≤ width) :
    Link.ThroughMoves text domain
      (ArgPost text domain l v w backPC m workspace width p len id arity work calls
        remaining rest (ReleaseBatch.load effects banks (t 22) st (.literal value))) s := by
  obtain ⟨a, src, writes, parsed, mem, bound, source, literal, result⟩ :=
    visit.readLiteral entry space state.toArgMemory code ops iter read
  have idx := iter.index
  have small : t 22 < 15 := by omega
  rw [model.load state.balance small bound]
  unfold Batch.PaymentResult at result
  split
  · rename_i empty
    rw [if_pos empty] at result
    exact .done ⟨a, writes, result.2⟩
  rename_i funded
  rw [if_neg funded] at result
  obtain ⟨_, r, arg⟩ := result
  let fee := Batch.valueCost work value.length
  have paid := mem.charged visit entry space fee
  have room : value.length ≤ width := by omega
  have before := (ArgWrites.charge (work := fee) visit).trans writes
  have view := state.view.parsed visit entry space parsed fee
  apply (visit.advance arg entry space.toRegisterSpace code ops.uleb.toImage ops paid.fields
    source small bound (fun _ => room) paid.selection idx).map
  rintro back ⟨u, k, z, sp, step⟩
  have after := paid.written (src := src) visit entry space sp small bound (fun _ => room)
  refine ⟨_, (ArgWrites.write (p := src) visit space.toWriteSpace sp small bound (fun _ => room)).trans before,
    fee, k, z, valueCost.total, ⟨after, loadedLiteral.balance state.balance (by omega), ?_⟩, step⟩
  exact view.updated (visit.cellArea space.toRegisterSpace sp)
    ((literal fee).saved source visit space.toWriteSpace sp) small bound (fun _ => room)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
