import WalkExecAllHashEntry
import WalkExecAllHashHeader
import ExecHashPathPacked

/-! The dispatch entry and the PATH header retain the caller's
  frame. No witness read or bank pop has run yet. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start p q : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs ys rest : Bytes}
  {b : UInt8}

theorem BaseHandler.pathHeader {f : HashOp.PathFields}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (code : HashOp.PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source)
    (family : b.toNat/16 = 7)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (f.wire++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b f.wire rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 7 pos f.wire rest s t m) :
    if f.canonical then
      ∃ v h, SliceCaller e v (e.start+273) b h ∧ BaseArgs e.v v e.start b ∧
        WriteState e lengths storage k (pos+1+f.wire.length) rest (dispatchState st)
          h (Batch.unitCost work) (calls+1) cursor ∧
        readLE h 1 (HashOp.base v+109) = f.tag.toNat ∧
        readLE h 1 (HashOp.base v+167) = f.mode.toNat ∧
        readLE h 1 (HashOp.base v+111) = f.widths.toNat ∧
        readLE h 1 (HashOp.base v+108) = f.index.toNat ∧
        readLE h 1 (HashOp.base v+110) = f.node.toNat ∧
        ∃ n t, HashOp.Active e.domain v t (e.start+273) h ∧
          Link.AtPC e.text e.domain s n (sites.hash+201) t h
    else e.result none s := by
  obtain ⟨v, _, _, caller, abi, active, cmp, op, kind, hit, current⟩ :=
    handler.hashEnter layout (.inl rfl) family paid before initial ready
  obtain ⟨_, _, frame, link, rd, dest, entry⟩ :=
    select.path handler.move.image hit active cmp op kind
  obtain ⟨above, separate, header, wire, input⟩ := current.hashRead handler abi
  simp only [HashOp.PathFields.wire, List.cons_append] at input
  obtain ⟨_, _, _, live, changes, tag, pair, mode, field, next, done⟩ :=
    code.fields handler.links.leaf entry frame link rd dest above separate header wire input
  obtain ⟨a,same,rest',decoded⟩ :=
    code.tag.decode (f := f) (endBytes := rest) layout handler.links.leaf done live tag pair
      above separate header wire next
  have := active.stack.top
  have changed : HashOp.HeaderWrites v a (HashOp.saved v m) :=
    fun i area rd => (same i (by omega) (by omega) rd).trans (changes i area rd)
  obtain ⟨advanced,spills⟩ := current.hashAdvance handler abi rest' changed
  unfold HashOp.PathDecoded at decoded
  by_cases canonical : f.canonical
  · rw [if_pos canonical] at decoded ⊢
    refine ⟨v,a,caller.keep spills,abi,advanced,?_,?_,?_,decoded⟩
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans tag
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans mode
    exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans field
  rw [if_neg canonical] at decoded ⊢
  exact handler.hashReject (caller.keep spills) advanced.kept decoded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
