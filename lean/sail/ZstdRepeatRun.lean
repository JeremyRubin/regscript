import ZstdLiteralBlock
import ZstdRepeatPrefix
import ZstdAfterBlock

/-! A complete positive release decode from the public entry to the
  caller, including the two imported memset calls. Each returned byte
  equals the value in the original encoded run. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {fuel pc : Nat} {b : Byte}

private theorem bindFills {post next : Cpu → Prop}
    (run : Link.ThroughFills text domain post s)
    (step : ∀ t, post t → Link.ThroughFills text domain next t) :
    Link.ThroughFills text domain next s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

namespace Block

structure ShortRun (v u : Registers) (a : RAM) : Prop where
  kind : Block.kind (byte u (frameRAM v a)) = 1
  width : Block.width u (frameRAM v a) = 1
  count : literalCount u (frameRAM v a) = v 14
  last : sequenceByte u (frameRAM v a) = 0

theorem shortRun (layout : RepeatLayout v a b) (call : BlockCall v w u a 8570) : ShortRun v u a := by
  have base := call.data.trans layout.ptr
  have first : byte u (frameRAM v a) = 8*v 14+1 := by rw [byte, base, layout.header]
  have mode : kind (byte u (frameRAM v a)) = 1 := by rw [kind, first]; omega
  have bit : (8*v 14+1) &&& 4 = 0 := by
    rw [show (8*v 14+1) &&& 4 = (8*v 14+1) &&& ((2^3-1) &&& 4) from rfl,
      ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod,
      show (8*v 14+1)%2^3 = 1 by omega]
    rfl
  have size : width u (frameRAM v a) = 1 := by rw [width, plainWidth, first, if_pos bit]
  refine ⟨mode, size, ?_, ?_⟩
  · rw [literalCount, if_pos size, first]; omega
  rw [sequenceByte, used, cost, mode, if_neg (by decide), size, base]
  exact layout.last

theorem residentInput (h : RepeatEntry domain v m b) (layout : RepeatLayout v a b)
    (frame : ReturnFrame v w m (frameRAM v a)) (call : BlockCall v w u a 8570)
    (hit : Link.AtPC text domain s fuel 8814 u (frameRAM v a)) :
    RepeatInput domain u (frameRAM v a) (v 13) := by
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
  have := h.minSize
  have := call.output
  have := call.sp
  have := call.limit
  have := call.data.trans layout.ptr
  have := call.len.trans layout.len
  have span : v 11+4 < 2^64 := h.source.fits
  have bottom : sp u+848 = inner v := by unfold sp; omega
  have ready : Input domain u := by
    refine ⟨⟨fixed, by omega, fun i lo hi => h.scratch i (by omega) (by omega)⟩, by omega,
      ?_, .inl (by omega)⟩
    intro i lo hi
    exact h.source.mapped i (by omega) (by change i < v 11+4; omega)
  have run := shortRun layout call
  have := run.count
  have := run.width
  refine ⟨ready, by omega, fun i lo hi => h.scratch i (by omega) (by omega),
    by omega, by omega, by omega, fun i lo hi => h.mapped i (by omega) (by omega), ?_, ?_, ?_,
    ?_, ?_, ?_, run.kind, by omega, by omega, by omega, run.last⟩
  · rw [call.limit]; exact h.buffer
  · rw [call.limit]; exact h.outputFits
  · rw [call.limit]; exact h.small
  · rw [call.output]; exact layout.dst
  · rw [call.output]; exact layout.pos
  rw [call.output]; exact layout.tape

end Block

theorem zstdRepeatDecode (entry : Ready s v (ptr 8532)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m b) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧ r 10 = 1 ∧
      (∀ i, i < v 14 → (z (v 13 + i)).toNat = b.toNat) ∧
      Link.AtPC text domain back 67 pc r z) s := by
  apply bindFills (zstdToBlock entry ram h.toDirectEntry h.source h.prefixOk)
  rintro back ⟨w, u, args, frame, call, hit⟩
  have layout := h.layout w
  have run := Block.shortRun layout call
  have input := Block.residentInput h layout frame call hit
  apply (Block.zstdRepeatBlock hit input call.link).map
  rintro resume ⟨t, z, same, ok, written, returned⟩
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have keep : ∀ i, live v i → z i = frameRAM v (parsed v w m (repeatBody (v 14) b)) i := by
    intro i liveByte
    unfold live at liveByte
    apply written.keep i
    · rw [call.sp]; omega
    · omega
    rw [call.output]; omega
  obtain ⟨r, intact, result, done⟩ :=
    zstdAfterBlock h.toDirectEntry link args frame call same keep returned
  have pos := written.pos.trans run.count
  rw [call.output] at pos
  change readLE z 4 (stack v+16) = v 14 at pos
  rw [blockResult, ok, if_neg (by decide), pos] at result
  refine ⟨r, z, intact, by simpa using result, ?_, done⟩
  intro i lo
  have := run.count
  rw [written.bytes _ (by omega) (by omega), call.data, layout.ptr, run.width]
  exact layout.symbol

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
