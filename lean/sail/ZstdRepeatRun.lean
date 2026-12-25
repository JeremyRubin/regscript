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
  {fuel pc n : Nat} {b : Byte} {f : RunForm} {body : List Byte}

private theorem bindFills {post next : Cpu → Prop}
    (run : Link.ThroughFills text domain post s)
    (step : ∀ t, post t → Link.ThroughFills text domain next t) :
    Link.ThroughFills text domain next s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

namespace Block

theorem LiteralInput.fromCall (h : LiteralEntry domain v m body)
    (layout : LiteralLayout v a body) (frame : ReturnFrame v w m (frameRAM v a))
    (call : BlockCall v w u a 8569)
    (hit : Link.AtPC text domain s fuel 8813 u (frameRAM v a)) :
    Input domain u ∧ ∀ i x, body[i]? = some x →
      (frameRAM v a (u 11 + i)).toNat = x.toNat := by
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
  rw [List.length_append] at span
  have bottom : sp u+848 = inner v := by unfold sp; omega
  have ready : Input domain u := by
    refine ⟨⟨fixed, by omega, fun i lo hi => h.scratch i (by omega) (by omega)⟩, by omega,
      ?_, .inl (by omega)⟩
    intro i lo hi
    apply h.source.mapped i (by omega)
    rw [List.length_append]
    omega
  refine ⟨ready, ?_⟩
  intro i x mem
  rw [call.data, layout.ptr]
  exact layout.payload i x mem

theorem residentInput (h : LiteralEntry domain v m body)
    (layout : LiteralLayout v a body) (call : BlockCall v w u a 8569)
    (ready : Input domain u) {tag : Nat} (mode : kind (byte u (frameRAM v a)) = tag)
    (pos : 0 < literalCount u (frameRAM v a)) (limit : literalCount u (frameRAM v a) ≤ v 14)
    (size : u 12 = used u (frameRAM v a)+1) (last : sequenceByte u (frameRAM v a) = 0) :
    LiteralInput domain u (frameRAM v a) (v 13) tag := by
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
  refine ⟨ready, by omega, fun i lo hi => h.scratch i (by omega) (by omega),
    by omega, by omega, by omega, fun i lo hi => h.mapped i (by omega) (by omega), ?_, ?_, ?_,
    ?_, ?_, ?_, mode, by omega, pos, size, last⟩
  · rw [call.limit]; exact h.buffer
  · rw [call.limit]; exact h.outputFits
  · rw [call.limit]; exact h.small
  · rw [call.output]; exact layout.dst
  · rw [call.output]; exact layout.pos
  rw [call.output]; exact layout.tape

theorem Written.finish {tag : Nat} {z : RAM} {t : Registers}
    (written : Written u (frameRAM v a) z (v 13) tag) (h : LiteralEntry domain v m body)
    (link : v 1 = address pc) (args : Arguments v w 8531) (frame : ReturnFrame v w m (frameRAM v a))
    (call : BlockCall v w u a 8569) (count : literalCount u (frameRAM v a) = n)
    (same : Preserved u t) (ok : t 10 = 1) (returned : Link.AtPC text domain s fuel 8688 t z) :
    ∃ r, Preserved v r ∧ r 10 = (decide (n = v 14)).toNat ∧
      Link.AtPC text domain s (fuel+29) pc r z := by
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have keep : ∀ i, live v i → z i = frameRAM v a i := by
    intro i liveByte
    unfold live at liveByte
    apply written.keep i
    · rw [call.sp]; omega
    · omega
    rw [call.output]; omega
  obtain ⟨r, intact, result, done⟩ :=
    zstdAfterBlock h.toDirectEntry link args frame call same keep returned
  have actual := written.pos.trans count
  rw [call.output] at actual
  change readLE z 4 (stack v+16) = n at actual
  rw [blockResult, ok, if_neg (by decide), actual] at result
  exact ⟨r, intact, result, done⟩

end Block

theorem zstdRepeatResult (entry : Ready s v (ptr 8531)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m f n b)
    (admitted : f.width+2 ≤ v 14) (pos : 0 < n) (limit : n ≤ v 14) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧ r 10 = (decide (n = v 14)).toNat ∧
      (∀ i, i < n → (z (v 13 + i)).toNat = b.toNat) ∧
      Link.AtPC text domain back 67 pc r z) s := by
  apply bindFills (zstdToBlock (body := repeatBody (v 14) f n b) entry ram
    h.toDirectEntry h.source (h.prefix.trans (if_pos admitted)))
  rintro back ⟨w, u, args, frame, call, hit⟩
  have layout := h.layout w
  obtain ⟨ready, bytes⟩ := Block.LiteralInput.fromCall h.toLiteralEntry layout frame call hit
  have run := Block.runAt h.fitsCount bytes
  have input := Block.residentInput h.toLiteralEntry layout call ready run.mode
    (by rw [run.count]; exact pos) (by rw [run.count]; exact limit)
    (by rw [call.len, layout.len, RunForm.payloadLength, Block.used, Block.cost, run.mode,
      if_neg (by decide), run.header]) run.last
  apply (Block.zstdRepeatBlock hit input call.link).map
  rintro resume ⟨t, z, same, ok, written, returned⟩
  obtain ⟨r, intact, result, done⟩ :=
    written.finish h.toLiteralEntry link args frame call run.count same ok returned
  refine ⟨r, z, intact, result, ?_, done⟩
  intro i lo
  have := run.count
  rw [written.bytes i (by omega)]
  exact run.symbol

theorem zstdRepeatDecode (entry : Ready s v (ptr 8531)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m f (v 14) b)
    (admitted : f.width+2 ≤ v 14) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧ r 10 = 1 ∧
      (∀ i, i < v 14 → (z (v 13 + i)).toNat = b.toNat) ∧
      Link.AtPC text domain back 67 pc r z) s := by
  simpa using zstdRepeatResult entry ram link h admitted (by omega) (Nat.le_refl _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
