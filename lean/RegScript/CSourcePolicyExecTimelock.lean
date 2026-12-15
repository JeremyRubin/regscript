import RegScript.CSourceTimelockValue
import RegScript.CSourcePolicyExecCursor

namespace RegScript.CSource.PolicyExec.Timelock
open VM MixedExec

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (kind : UInt8) :=
  withOperand e.fetch e s ord fun v next => do
    let w ← amount (v.bytes s.cells.memory)
    guard (allows kind e.ctx w)
    return next

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (m : CTimelock.Mode)
    (frame : ExecFrame) (pc : Nat) (sel : UInt8) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (input : s.code.unread e.program = sel :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord m.op)
      (policy e.ctx frame pc 0 [m.op,sel] (view e s)) := by
  have ver : (e.ctx.version % (2^32)).toNat = (version e.ctx).toNat := by
    unfold version
    rw [UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
  rw [CTimelock.raw_step _ _ _ _ _ _ _ ver, ← ordinal]
  unfold call
  apply withOperand_eq _ _ _ _ e.sized good input
  intro r v bs suffix valid _ val size
  simp only [val,amount_eq]
  cases result : CTimelock.amountBits bs with
  | none => exact .none
  | some w =>
    simp only [bind,Option.bind_some,allows_eq]
    cases permitted : CTimelock.allowed m.op (version e.ctx) e.ctx.lockTime e.ctx.sequence w with
    | false => exact .none
    | true => exact .some ⟨suffix,valid,rfl⟩

theorem call_span (e : Env σ) (s : State σ) (ord : Option UInt8) (kind : UInt8) :
    KeepsSpan s (call e s ord kind) := by
  apply keepsOperand
  intro a out
  apply keepBind
  intro w
  apply keepBind
  intro _
  intro t eq
  cases eq
  rfl

end RegScript.CSource.PolicyExec.Timelock
