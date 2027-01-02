import WalkExecAllShaInitial
import WalkExecAllSegmentStream
import ExecPolicySizeTail

/-! Pass the parsed selector count and the 64 descriptor slots to rs_stream_segments. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {s : Cpu} {t u : Registers}
  {a m : RAM} {slots fuel ext pc : Nat}
  {args : Bytes}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments ptr : Nat}

theorem StreamFrame.fits (h : StreamFrame domain t u pc m f)
    (hit : Link.AtPC text domain s fuel ext u m) : ∀ i, u i < 2^64 :=
  PolicyOp.Size.AtWord.fits hit h.stack.fits (fun i outside =>
    h.fixed i (by simp [volatile]; omega) (by omega) (by simp [ExtensionOp.slots]; omega))

theorem StreamFrame.prepare (h : StreamFrame e.domain t u pc m f)
    (code : Stream.SourceCode (loadLinked e.text 0) ext source segments)
    (image : Link.Image e.text) (wire : Encoding args f)
    (machine : t 10 = e.v 10) (readerEq : t 11 = e.v 2+10088)
    (top : t 2+112 = e.v 2) (room : execStackDepth ≤ e.v 2)
    (hit : Link.AtPC e.text e.domain s fuel (ext+277) u m) (size : u 10 = f.count) :
    ∃ v n, StreamFrame e.domain t v pc m f ∧ v 1 = address (ext+285) ∧
      v 12 = f.count ∧ SegmentArgs e (SegmentOp.streamArgs v) ∧
      SegmentOp.streamArgs v 12 = ExtensionOp.base t+192 ∧
      SegmentOp.streamArgs v 13 = ExtensionOp.base t+120 ∧
      Link.AtPC e.text e.domain s n segments v m := by
  let v := put (prepareRegs rv u) 1 (address (ext+285))
  have next : StreamFrame e.domain t v pc m f := by
    unfold v prepareRegs
    refine StreamFrame.temp ?_ _ _ (.inr rfl)
    iterate 6 refine StreamFrame.temp ?_ _ _ (.inl rfl)
    exact h
  have first := hit.then_tail image (by decide) (code.prepare rv u)
  have mask : rv.mask (u 10) 255 = f.count := by
    rw [size]
    exact (show ∀ i : Fin 256, rv.mask i.val 255 = i.val by decide +kernel)
      ⟨_,wire.bounds.2.2.2⟩
  have sp : SegmentOp.streamArgs v 2 = ExtensionOp.base t := h.sp
  have dest : SegmentOp.streamArgs v 12 = ExtensionOp.base t+192 := h.addr (by decide)
  have ptr : SegmentOp.streamArgs v 13 = ExtensionOp.base t+120 := h.addr (by decide)
  refine ⟨v, _, next, rfl, mask, ?_, dest, ptr,
    first.then_tail image (by decide) (RV64.Replay.direct_call code.segmentsCall _)⟩
  have := h.stack.top
  refine ⟨?_, ?_, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · exact (show rv.plus (u 8) 0 = t 10 by rw [h.machine]; exact Nat.mod_eq_of_lt (h.stack.fits 10)).trans machine
  · exact (show rv.plus (u 18) 0 = t 11 by rw [h.rd]; exact Nat.mod_eq_of_lt (h.stack.fits 11)).trans readerEq
  unfold SegmentOp.bottom; omega

theorem StreamFrame.returned {ok : Bool}
    (h : StreamFrame domain t u pc m f)
    (code : Stream.SourceCode (loadLinked text 0) ext source segments)
    (image : Link.Image text)
    (answer : PolicyOp.Answer text domain s (SegmentOp.streamArgs u) (ext+285) a ok)
    (saved : ∀ i, ExtensionOp.base t+1236 ≤ i → i < t 2 → a i = m i) :
    ∃ v n, StreamFrame domain t v pc a f ∧ v 10 = ok.toNat ∧
      Link.AtPC text domain s n (if ok then ext+286 else ext+530) v a := by
  obtain ⟨n, v, kept, status, hit⟩ := answer
  have after := h.keep ((SegmentOp.streamArgs.preserved _).trans kept) saved
  refine ⟨v, n+1, after, status, hit.then_tail image (by decide) ?_⟩
  rw [code.returned, status]
  cases ok <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
