import WalkExecAllChainOperand
import WalkExecAllChainSegments
import WalkExecAllHashVectorInvoke
import ExecHashChainRead

/-! Stop and widths are read even when the index proves too wide.
  The segment call keeps the starting index in s3 and writes its count
  to a different slot from both of the immediate bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v u : Registers} {s : Cpu} {m : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start p q : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs ys tags rest : Bytes}
  {b stop packed count : UInt8}

theorem BaseHandler.chainHeader
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (code : ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.operand sites.segments)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (caller : SliceCaller e v (e.start+248) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos (stop::packed::count::(tags++rest)) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+248) m) (ok : u 10 = 1)
    (seed : HashSpan e lengths storage st v m 48 p xs)
    (index : HashSpan e lengths storage st v m 1208 q ys)
    (size : count.toNat = tags.length)
    (hit : Link.AtPC e.text e.domain s fuel (sites.hash+121) u m) :
    if ys.length ≤ 8 then
      ∃ w a, SliceCaller e v (e.start+248) b a ∧ HashSlots e v w 136 ∧
        HashOp.Active e.domain v w (e.start+248) a ∧ w 19 = VM.unsigned ys ∧
        readLE a 1 (HashOp.base v+120) = stop.toNat ∧ readLE a 1 (HashOp.base v+104) = packed.toNat ∧
        HashSpan e lengths storage st v a 48 p xs ∧
        SegmentReturn e s w (sites.hash+150) lengths storage k (pos+2+1+tags.length)
          rest a calls cursor (SegmentOp.decode k.ids.head? tags st)
    else e.result none s := by
  let tail := count::(tags++rest)
  let len := pos+(stop::packed::tail).length
  let a := chainRAM v len stop packed tail m
  obtain ⟨above, separate, header, wire, input⟩ := ready.hashRead handler abi
  obtain ⟨_, _, active, endAt, field, next, read⟩ :=
    code.fields handler.links.leaf hit frame ok above separate header wire input
  have writes : HashOp.HeaderWrites v a m :=
    (byteRAM.writes (slot := 104) (by decide)).trans (byteRAM.writes (slot := 120) (by decide))
  obtain ⟨advanced, spills⟩ :=
    ready.hashAdvance (pre := [stop,packed]) handler abi next writes
  have := abi.sp
  have := abi.reader
  have retained (i : Nat) (lo : HashOp.base v+1208 ≤ i) (hi : i < HashOp.base v+1208+16) :
      a i = m i :=
    chainRAM.keep (by omega) (by omega) (by unfold HashOp.base at hi; omega)
  have value := index.header abi retained writes
  have entered := code.enter layout handler.move.image read active value.ptr value.size value.borrow
  have saved := caller.keep spills
  split
  · rename_i short
    rw [if_pos short] at entered
    obtain ⟨_, _, live, link, machine, rd, buffer, dest, first, call⟩ := entered
    obtain ⟨w, held, slots, current, result⟩ :=
      handler.chainSegments segments abi advanced live link machine rd buffer dest size call
    refine ⟨w, a, saved, slots, current, (held 19 rfl).trans first, endAt, field,
      seed.header abi ?_ writes, result⟩
    exact fun i lo hi => chainRAM.keep (by omega) (by omega) (by unfold HashOp.base at hi; omega)
  rename_i wide
  rw [if_neg wide] at entered
  exact handler.hashReject saved advanced.kept entered

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
