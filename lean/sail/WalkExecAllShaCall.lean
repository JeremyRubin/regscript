import WalkExecAllShaOutput
import WalkExecAllShaSegments
import VerifierExecShaConstants
import ExecShaResume

/-! Place the descriptor array, saved bytes and result buffer in the continuation ABI. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}
variable {sha : Nat}

theorem BaseHandler.streamCall
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (bytes : e.bytes = rodata)
    (below : 0x1bbe0 ≤ e.v 2-execStackDepth)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (live : StreamCharged e t u m f ptr raw parts)
    (table : StreamTable e t m parts)
    (hit : Link.AtPC e.text e.domain s fuel (ext+467) u m) :
    ∃ v n, Preserved (put u 1 (address (ext+485))) v ∧
      v 16 = ExtensionOp.base t+17 ∧
      Sha.Args e.domain v (ext+485) m raw parts (streamFinal f) f.framed ∧
      Link.AtPC e.text e.domain s n sha v m := by
  have top := caller.inner.top.trans caller.args.sp
  have stack := live.frame.stack
  have := stack.top
  have := stack.fits 2
  have bound := table.bound
  have rom := ready.state.rom.toRodata
  rw [handler.origin, bytes] at rom
  let v := put (resumeRegs rv u) 1 (address (ext+485))
  have held : Preserved u (resumeRegs rv u) := by
    unfold resumeRegs
    iterate 6 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
    exact fun _ _ => rfl
  have kept : Preserved (put u 1 (address (ext+485))) v := by
    intro i quiet
    unfold v put
    split
    · rfl
    exact held i quiet
  have start := hit.then_tail handler.move.image (by decide) (finish.resume rv u)
  have call : Link.AtPC e.text e.domain s (fuel+7+2) sha v m :=
    start.then_tail handler.move.image (by decide) (RV64.Replay.direct_call finish.shaCall _)
  have sp : v 2 = ExtensionOp.base t := live.frame.sp
  have p : v 12 = ExtensionOp.base t+192 := by
    change rv.plus (u 2) 192 = _
    rw [live.frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  have dst : v 16 = ExtensionOp.base t+17 := by
    change rv.plus (u 2) 17 = _
    rw [live.frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  have clear (p n : Nat) (valid : SegmentValid e p n) : Sha.Outside v p n := by
    have := valid.1
    unfold Sha.Outside Sha.base
    omega
  have arg : v 10 = ptr := live.arg
  have mapped := stack.mapped
  refine ⟨v, _, kept, dst, ?_, call⟩
  refine ⟨?_, rfl, by omega, ?_, sha_constants rom, ?_, arg.symm ▸ live.span.value, ?_,
    ?_, ?_, ?_, ?_, by omega, by omega, ?_, live.framing, ?_, by omega, by omega⟩
  · refine PolicyOp.Size.AtWord.fits call stack.fits ?_
    intro i outside
    have quiet : volatile i = false := by simp [volatile]; omega
    refine (kept i quiet).trans ?_
    rw [put, if_neg (by omega)]
    exact live.frame.fixed i quiet (by omega) (by simp [ExtensionOp.slots]; omega)
  · intro i lo hi
    unfold Sha.base at lo hi
    exact handler.segmentMapped i (by omega) (by omega)
  · unfold Sha.base; omega
  · change rv.plus (u 19) 0 = _
    have := live.span.bounds
    rw [live.size]; exact Nat.mod_eq_of_lt (by omega)
  · rw [arg]; exact clear _ _ live.span.valid
  · rw [p]
    intro i bs item
    obtain ⟨q, addr, len, value, size, valid⟩ := table.table i bs item
    exact ⟨q, addr, len, value, size, clear _ _ valid⟩
  · change rv.plus (u 18) 0 = _
    rw [live.count]; exact Nat.mod_eq_of_lt (by omega)
  · exact fun i lo hi => mapped i (by omega) (by omega)
  · change rv.ltU 0 (u 14) = _
    rw [live.final]; cases streamFinal f <;> rfl
  exact fun i lo hi => mapped i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
