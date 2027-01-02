import WalkExecAllHashEntry
import WalkExecAllHashHeader
import ExecHashChainPacked

/-! The dispatch entry and both CHAIN headers retain the caller's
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

theorem BaseHandler.chainHeader {f : HashOp.ChainFields}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take start)
    (family : b.toNat/16 = 14)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((f.wire ++ tags)++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (f.wire ++ tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos (f.wire ++ tags) rest s t m) :
    if f.canonical then
      ∃ v h, SliceCaller e v (e.start+273) b h ∧ BaseArgs e.v v e.start b ∧
        WriteState e lengths storage k (pos+1+f.wire.length) (tags++rest) (dispatchState st)
          h (Batch.unitCost work) (calls+1) cursor ∧
        readLE h 1 (HashOp.base v+88) = f.digit.toNat ∧
        readLE h 1 (HashOp.base v+128) = f.stop.toNat ∧
        readLE h 1 (HashOp.base v+112) = f.widths.toNat ∧
        readLE h 1 (HashOp.base v+167) = f.count.toNat ∧
        HashOp.SeedReady e.text e.domain s v (e.start+273) sites.hash h f.seed
    else e.result none s := by
  obtain ⟨v, _, _, caller, abi, active, cmp, op, kind, hit, current⟩ :=
    handler.hashEnter layout (.inr rfl) family paid before initial ready
  obtain ⟨_, _, frame, link, rd, dest, entry⟩ :=
    select.chain handler.move.image hit active cmp op kind
  rw [List.append_assoc] at current
  obtain ⟨above, separate, header, wire, input⟩ := current.hashRead handler abi
  simp only [HashOp.ChainFields.wire, List.cons_append] at input
  obtain ⟨_, _, _, live, changes, sel, digit, endAt, field, next, done⟩ :=
    code.fields handler.links.leaf entry frame link rd dest above separate header wire input
  obtain ⟨a,same,rest',count,decoded⟩ :=
    code.tag.decode (f := f) (endBytes := tags++rest) layout handler.links.leaf done live sel
      above separate header wire next
  have := active.stack.top
  have changed : HashOp.HeaderWrites v a (HashOp.saved v m) :=
    fun i area rd => (same i (by omega) (by omega) rd).trans (changes i area rd)
  obtain ⟨advanced,spills⟩ := current.hashAdvance handler abi rest' changed
  by_cases canonical : f.canonical
  · rw [if_pos canonical] at decoded ⊢
    refine ⟨v,a,caller.keep spills,abi,advanced,?_,?_,?_,count,decoded⟩
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans digit
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans endAt
    exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans field
  rw [if_neg canonical] at decoded ⊢
  exact handler.hashReject (caller.keep spills) advanced.kept decoded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
