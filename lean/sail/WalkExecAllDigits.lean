import WalkExecAllBaseCharge
import WalkExecAllDigitsModel
import WalkExecAllDigitsFinish
import ExecDigitsResult

/-! Connect the source and receipt to the full-state DIGITS transition.
  Only a valid, funded extraction can enter the destination writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.digitsSource
    (code : BaseOp.DigitsCode (loadLinked e.text 0) sites.base sites.byte sites.source writer)
    (write : StepWriter e lengths storage writer)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([hi,lo,off]++rest)
      st s a z work calls cursor w)
    (ready : WriteState e lengths storage k (pos+4) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (read : ReadStep e.v m a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (active : BaseOp.ByteCaller e.domain t u (e.start+356) m)
    (target : u 10 = t 10) (out : u 12 = BaseOp.base t+16)
    (input : SourceOp.Args u (sites.base+241) (hi.toNat/2).toUInt8)
    (high : readLE m 1 (BaseOp.base t+536) = hi.toNat)
    (low : readLE m 1 (BaseOp.base t+1566) = lo.toNat)
    (offset : readLE m 1 (BaseOp.base t+1568) = off.toNat)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (digitsResult k.ids.head? b hi lo off (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+4) rest) := by
  let f := ReleaseDigitFields.decode hi lo
  have := active.stack.top
  have := abi.sp
  have selector : f.source = (hi.toNat/2).toUInt8 := by
    unfold f
    rw [ReleaseDigitFields.bytewise]
  rw [← selector] at input
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input hit
  have entry := handler.ctrl.entry
  have layout := handler.links.entry.toLayout
  have image := handler.move.image
  simp only [digitsResult, ← show f = ReleaseDigitFields.decode hi lo from rfl]
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? f.source with
  | none =>
    rw [value] at src
    exact ready.failBase handler.control handler.links caller
      (code.missing handler.links.code layout image active src)
  | some xs =>
    rw [value] at src
    obtain ⟨p, _, back, borrow, clear, apart, _, small⟩ := src
    have result := code.run handler.links.code layout image active mapped target out high low
      offset back borrow clear apart small (handler.machine abi ready.state.budget)
    have balance := dispatchState.balance paid.before.balance.symm paid.funded
    dsimp only [Option.bind_some] at result ⊢
    rw [← balance] at result
    split
    · rename_i bad
      rw [if_pos bad] at result
      obtain ⟨r, same, answer⟩ := result
      have current := ready.scratch (z := r) entry handler.space handler.arena handler.origin
        (fun i area => same i (by omega))
      exact current.failBase handler.control handler.links
        (caller.keep (fun i live => same i (by omega))) answer
    rename_i valid
    rw [if_neg valid] at result
    obtain ⟨r, _, same, call⟩ := result
    obtain ⟨current, saved⟩ := handler.charge (args := [hi,lo,off]) (rest := rest) paid ready
      read caller abi (cost := f.count) (Nat.le_of_not_gt (fun short => valid (.inr short))) same
    exact current.finishBase handler.control entry handler.links write code.store saved abi
      (xs := digitsOutput xs off.toNat f.width.toNat f.count)
      (by
        rw [digitsOutput.length]
        exact Nat.le_trans (ReleaseDigitFields.bounds hi lo).2.2.1 (by decide))
      (by
        rw [digitsOutput.length]
        exact Nat.le_trans (Nat.add_le_add_left (ReleaseDigitFields.bounds hi lo).2.2.1 536)
          (by decide)) call

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
