import WalkExecAllBankEditCopy
import WalkExecAllBankEditPay
import WalkExecAllHashVectorInvoke
import WalkExecAllBankModel

/-! A successful indexed copy leaves the descriptor itself unchanged.
  A rejected copy need only return its failure status and preserve the
  caller's bytes, even if PUSHFRONT has moved the descriptor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
variable {k : Scope} {pos cursor pc fuel start entry store ret fwd age reg : Nat}
  {s back : Cpu} {v u w : Registers} {rest : Bytes} {work : Work} {calls : UInt32}
  {op : UInt8} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem StorePreserved.count
    (same : StorePreserved e v id a z m)
    (data : PushOp.Bank e.domain z (poolBase e.v+24 * id) lengths storage bank b first) :
    readLE a 4 (poolBase e.v+24 * id+12) = bank.values.length :=
  (read_same _ _ (fun j lo hi => same.row j (by omega) (by omega))).trans data.row.countEq

theorem StorePreserved.head
    (same : StorePreserved e v id a z m)
    (data : PushOp.Bank e.domain z (poolBase e.v+24 * id) lengths storage bank b first) :
    readLE a 4 (poolBase e.v+24 * id+8) = first :=
  (read_same _ _ (fun j lo hi => same.row j (by omega) (by omega))).trans data.row.start

theorem StorePreserved.reject
    (same : StorePreserved e v id a z m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e v pc op m) (found : st.banks[id]? = some bank)
    (touched : BankTouch e.v id a m) (answer : PolicyOp.Answer e.text e.domain s v pc a false) :
    e.result none s := by
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  have control := touched.control handler small
  exact handler.hashReject (caller.keep same.caller)
    (fun i live away => (control.caller i live away).trans (ready.kept i live away)) answer

theorem editRetreat
    (row : PushOp.Bank e.domain m p lengths storage bank b first)
    (valid : next < b.capacity) :
    PushOp.Bank e.domain (storeLE m 4 (p+8) next) p lengths storage bank b next := by
  have data := row.row
  have := data.small
  refine ⟨⟨data.room,data.mapped,?_,?_,read_store _ _ _ _ (by omega),?_,?_,?_,
    valid,data.live,data.positive,data.limit,data.space⟩,row.shape,row.stride,row.side⟩
  all_goals
    refine (read_same _ _ (fun i lo hi => store_outside _ _ _ _ i (by omega))).trans ?_
  exact data.offset
  exact data.capacity
  exact data.countEq
  exact data.width
  exact data.stride

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
