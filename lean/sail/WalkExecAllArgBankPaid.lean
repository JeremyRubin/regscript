import WalkExecAllArgBankPost
import WalkExecAllArgBankEffects

/-! Every successful argument reaches the same register writer.
  Record its actual borrowed bytes after the budget receipt. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}
variable {effects : ReleaseBatch.Effects State} {out : Option State} {arg : Arg}

def ArgPaid (e : Main) (lengths storage : Nat) (l : Site) (w : Registers)
    (pc : Nat) (m : RAM) (p len : Nat) (id arity : UInt8)
    (work : Work) (calls : UInt32) (rest : Bytes) (writePC index : Nat)
    (out : Option State) (back : Cpu) :=
  ∃ a, ArgWrites e.v w e.workspace e.width a m ∧
    match out with
    | none => Batch.CallResult e.text e.domain back w pc a false
    | some final => ∃ pre xs src r,
        ArgBankState e lengths storage w a p len id arity work calls rest pre ∧ ArgSaved e a m ∧
        xs.length ≤ 520 ∧ final = loadedLiteral pre index xs ∧ VM.units xs.length < work.remaining.toNat ∧
        WriteSource e.domain e.v src xs.length ∧
        LiteralAt (receipt w a (Batch.valueCost work xs.length)) src xs ∧
        Batch.AtWrite e.text e.domain back l writePC w pc (poolBase e.v) index
          (row e.v id.toNat) src xs.length (receipt w a (Batch.valueCost work xs.length)) r

theorem ArgPaid.prefix
    (paid : ArgPaid e lengths storage l w pc a p len id arity work calls rest writePC index out s)
    (writes : ArgWrites e.v w e.workspace e.width a m) (saved : ArgSaved e a m) :
    ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC index out s := by
  obtain ⟨z,later,result⟩ := paid
  refine ⟨z,later.trans writes,?_⟩
  cases out with
  | none => exact result
  | some final =>
    obtain ⟨pre,xs,src,r,mem,kept,tail⟩ := result
    exact ⟨pre,xs,src,r,mem,kept.trans saved,tail⟩

theorem ArgBankState.pay
    (state : ArgBankState e lengths storage w a p len id arity work calls rest st)
    (writes : ArgWrites e.v w e.workspace e.width a m) (saved : ArgSaved e a m)
    (model : BankArgEffects effects) (small : index < 15) (bound : xs.length ≤ 520)
    (source : WriteSource e.domain e.v src xs.length)
    (literal : LiteralAt (receipt w a (Batch.valueCost work xs.length)) src xs)
    (payment : Batch.PaymentResult e.text e.domain s l writePC w pc (poolBase e.v) index
      (row e.v id.toNat) src xs.length a work) :
    ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC index
      (ReleaseBatch.load effects e.dir.cursorBanks index st (.literal xs)) s := by
  rw [model.load state.balance small bound]
  unfold Batch.PaymentResult at payment
  refine ⟨a,writes,?_⟩
  split at payment
  · rename_i short
    rw [if_pos short]
    exact payment.2
  rename_i enough
  rw [if_neg enough]
  obtain ⟨_,r,hit⟩ := payment
  exact ⟨st,xs,src,r,state,saved,bound,rfl,by omega,source,literal,hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
