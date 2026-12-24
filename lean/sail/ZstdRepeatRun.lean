import ZstdLiteralBlock
import ZstdRepeatPrefix
import ZstdAfterBlock

/-! A complete positive release decode from the public entry to the
  caller, including both imported memset calls. A short run reaches
  the final position check and returns false after writing its bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {fuel pc n : Nat} {b : Byte} {f : RunForm}

private theorem bindFills {post next : Cpu → Prop}
    (run : Link.ThroughFills text domain post s)
    (step : ∀ t, post t → Link.ThroughFills text domain next t) :
    Link.ThroughFills text domain next s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

namespace Block

theorem RepeatInput.fromCall (h : RepeatEntry domain v m f n b)
    (layout : RepeatLayout v a f n b) (frame : ReturnFrame v w m (frameRAM v a))
    (call : BlockCall v w u a 8570)
    (hit : Link.AtPC text domain s fuel 8814 u (frameRAM v a)) :
    Input domain u ∧ RunAt u (frameRAM v a) f n b := by
  have fixed : ∀ i, u i < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨word, val, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = u (i-1+1) at val
      rw [Nat.sub_add_cancel physical.1] at val
      rw [← val]; exact word.isLt
    rw [call.fixed i (by simp [volatile]; omega) (by omega) (by simp [decodeSlots]; omega)]
    exact frame.fits i
  have := h.top
  have := h.innerTop
  have := h.roomBelow
  have := h.dataAbove
  have := h.outputAbove
  have := call.output
  have := call.sp
  have := call.limit
  have := call.data.trans layout.ptr
  have := call.len.trans layout.len
  have span := h.source.fits
  rw [repeatBody, List.length_append, RunForm.payloadLength] at span
  have bottom : sp u+848 = inner v := by unfold sp; omega
  have ready : Input domain u := by
    refine ⟨⟨fixed, by omega, fun i lo hi => h.scratch i (by omega) (by omega)⟩, by omega,
      ?_, .inl (by omega)⟩
    intro i lo hi
    apply h.source.mapped i (by omega)
    rw [repeatBody, List.length_append, RunForm.payloadLength]
    omega
  refine ⟨ready, runAt h.fitsCount ?_⟩
  intro i x mem
  rw [call.data, layout.ptr]
  exact layout.payload i x mem

theorem residentInput (h : RepeatEntry domain v m f n b)
    (layout : RepeatLayout v a f n b) (call : BlockCall v w u a 8570)
    (ready : Input domain u) (run : RunAt u (frameRAM v a) f n b)
    (pos : 0 < n) (limit : n ≤ v 14) :
    RepeatInput domain u (frameRAM v a) (v 13) := by
  have := h.top
  have := h.innerTop
  have := h.roomBelow
  have := h.dataAbove
  have := h.outputAbove
  have := call.output
  have := call.sp
  have := call.limit
  have := call.data.trans layout.ptr
  have := call.len.trans layout.len
  have := ready.top
  have := run.count
  have := run.header
  refine ⟨ready, by omega, fun i lo hi => h.scratch i (by omega) (by omega),
    by omega, by omega, by omega, fun i lo hi => h.mapped i (by omega) (by omega), ?_, ?_, ?_,
    ?_, ?_, ?_, run.mode, by omega, by omega, by omega, run.last⟩
  · rw [call.limit]; exact h.buffer
  · rw [call.limit]; exact h.outputFits
  · rw [call.limit]; exact h.small
  · rw [call.output]; exact layout.dst
  · rw [call.output]; exact layout.pos
  rw [call.output]; exact layout.tape

end Block

theorem zstdRepeatResult (entry : Ready s v (ptr 8532)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m f n b)
    (admitted : f.width+2 ≤ v 14) (pos : 0 < n) (limit : n ≤ v 14) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧ r 10 = (decide (n = v 14)).toNat ∧
      (∀ i, i < n → (z (v 13 + i)).toNat = b.toNat) ∧
      Link.AtPC text domain back 67 pc r z) s := by
  apply bindFills (zstdToBlock entry ram h.toDirectEntry h.source (by rw [h.prefix, if_pos admitted]))
  rintro back ⟨w, u, args, frame, call, hit⟩
  have layout := h.layout w
  obtain ⟨ready, run⟩ := Block.RepeatInput.fromCall h layout frame call hit
  have input := Block.residentInput h layout call ready run pos limit
  apply (Block.zstdRepeatBlock hit input call.link).map
  rintro resume ⟨t, z, same, ok, written, returned⟩
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have keep : ∀ i, live v i → z i = frameRAM v (parsed v w m (repeatBody (v 14) f n b)) i := by
    intro i liveByte
    unfold live at liveByte
    apply written.keep i
    · rw [call.sp]; omega
    · omega
    rw [call.output]; omega
  obtain ⟨r, intact, result, done⟩ :=
    zstdAfterBlock h.toDirectEntry link args frame call same keep returned
  have actual := written.pos.trans run.count
  rw [call.output] at actual
  change readLE z 4 (stack v+16) = n at actual
  rw [blockResult, ok, if_neg (by decide), actual] at result
  refine ⟨r, z, intact, result, ?_, done⟩
  intro i lo
  have := run.count
  rw [written.bytes _ (by omega) (by omega)]
  exact run.symbol

theorem zstdRepeatDecode (entry : Ready s v (ptr 8532)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m f (v 14) b)
    (admitted : f.width+2 ≤ v 14) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧ r 10 = 1 ∧
      (∀ i, i < v 14 → (z (v 13 + i)).toNat = b.toNat) ∧
      Link.AtPC text domain back 67 pc r z) s := by
  simpa using zstdRepeatResult entry ram link h admitted (by omega) (Nat.le_refl _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
