import WalkExecAllHashEntry
import WalkExecAllHashHeader
import ExecHashChainHeader

/-! The dispatch entry and all four CHAIN bytes retain the caller's
  frame. No witness read or bank pop has run yet. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start p q : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs ys tags rest : Bytes}
  {b seed first stop packed count : UInt8}

theorem BaseHandler.chainHeader
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take sites.segments)
    (family : b.toNat/16 = 14)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((seed::first::stop::packed::count::tags)++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (seed::first::stop::packed::count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos (seed::first::stop::packed::count::tags) rest s t m) :
    ∃ v u h n, SliceCaller e v (e.start+265) b h ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k (pos+1+4) (count::(tags++rest)) (dispatchState st)
        h (Batch.unitCost work) (calls+1) cursor ∧
      HashOp.Active e.domain v u (e.start+265) h ∧
      readLE h 1 (HashOp.base v+88) = seed.toNat ∧
      readLE h 1 (HashOp.base v+80) = first.toNat ∧
      readLE h 1 (HashOp.base v+120) = stop.toNat ∧
      readLE h 1 (HashOp.base v+104) = packed.toNat ∧
      Link.AtPC e.text e.domain s n (sites.hash+130) u h := by
  obtain ⟨v, _, _, caller, abi, active, cmp, op, kind, hit, current⟩ :=
    handler.hashEnter layout (.inr rfl) family paid before initial ready
  obtain ⟨_, _, frame, link, rd, dest, entry⟩ :=
    select.chain handler.move.image hit active cmp op kind
  simp only [List.cons_append] at current
  obtain ⟨above, separate, header, wire, input⟩ := current.hashRead handler abi
  obtain ⟨_, _, _, live, changes, sel, digit, endAt, field, next, done⟩ :=
    code.fields handler.links.leaf entry frame link rd dest above separate header wire input
  have now : WriteState e lengths storage k (pos+1)
      ([seed,first,stop,packed]++(count::(tags++rest))) (dispatchState st)
      (HashOp.saved v m) (Batch.unitCost work) (calls+1) cursor := current
  obtain ⟨advanced, spills⟩ :=
    now.hashAdvance (pre := [seed,first,stop,packed]) handler abi next changes
  exact ⟨v, _, _, _, caller.keep spills, abi, advanced, live, sel, digit, endAt, field, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
