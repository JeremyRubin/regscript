import ZstdRepeatRun
import ZstdMismatch
import ZstdBlockDirect

/-! Total outcome for a representable RLE header and no sequences.
  A prefix with too little declared space fails before block entry.
  Empty or excessive counts fail in the block. A short run fails at
  the final position check after the requested literals were written. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {fuel pc n declared : Nat} {b : Byte} {f : RunForm}

private theorem invalidBlock (h : RepeatEntry domain v m f n b)
    (frame : ReturnFrame v w m (frameRAM v a)) (call : BlockCall v w u a ZstdPC.decode)
    (layout : LiteralLayout v a (f.payload n b))
    (hit : Link.AtPC text domain s fuel ZstdPC.block u (frameRAM v a))
    (bad : n = 0 ∨ v 14 < n) :
    Block.Rejected domain s fuel (ZstdPC.decode+119) u (frameRAM v a) := by
  obtain ⟨input, bytes⟩ := Block.LiteralInput.fromCall h.toLiteralEntry layout frame call hit
  have run := Block.runAt h.fitsCount bytes
  have raw : Block.kind (Block.byte u (frameRAM v a)) ≤ 1 := by rw [run.mode]; decide
  have := run.count
  have := call.limit
  rcases bad with empty | large
  · have := (call.len.trans layout.len).trans (f.payloadLength n b)
    have used : Block.used u (frameRAM v a) = f.width+1 := by
      rw [Block.used, Block.cost, run.mode, if_neg (by decide), run.header]
    have result := Block.zstdBlockNoSequences hit input call.link raw (by omega) (by omega) run.last
    rw [if_pos (.inr (by omega))] at result
    exact result
  exact Block.zstdBlockOverrun hit input call.link raw (.inl (by omega))

theorem zstdRepeatVerdict (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : RepeatEntry domain v m f n b) :
    Link.ThroughFills text domain (fun back => ∃ r z, Preserved v r ∧
      r 10 = (decide (f.width+2 ≤ v 14 ∧ n = v 14)).toNat ∧
      Link.AtPC text domain back 243 pc r z) s := by
  by_cases enough : f.width+2 ≤ v 14
  · by_cases ok : 0 < n ∧ n ≤ v 14
    · apply (zstdRepeatResult entry ram link h enough ok.1 ok.2).map
      rintro back ⟨r, z, same, val, _, returned⟩
      exact ⟨r, z, same, by simpa [enough] using val, returned.weaken 176⟩
    apply (zstdToBlock (body := repeatBody (v 14) f n b) entry ram
      h.toDirectEntry h.source (h.prefix.trans (if_pos enough))).map
    rintro back ⟨w, u, args, frame, call, hit⟩
    have reject := invalidBlock h frame call (h.layout w) hit (by omega)
    obtain ⟨r, z, same, status, returned⟩ := Block.rejectedDirect h.toDirectEntry link args
      frame call reject
    have := h.size
    exact ⟨r, z, same, by rw [decide_eq_false (by omega)]; exact status, returned⟩
  have bad : prefixResult (v 11) (repeatBody (v 14) f n b) ≠ v 14 := by
    rw [h.prefix, if_neg enough]
    exact Ne.symm h.size
  apply (zstdMismatch entry ram link h.toDirectEntry h.source bad).map
  rintro back ⟨w, r, _, same, status, returned⟩
  exact ⟨r, _, same, by rw [decide_eq_false (by omega)]; exact status, returned.weaken 100⟩

/-- A direct wire declaration that disagrees with the caller's nonzero size
  cannot reach compressed_block, independent of the literal header. -/
theorem zstdRepeatWrongSize (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v)
    (source : Source domain v m (repeatBody declared f n b))
    (small : declared ≤ 131072) (mismatch : declared ≠ v 14) :
    Link.ThroughFills text domain (fun back =>
      ∃ w r, Arguments v w ZstdPC.raw ∧ Preserved v r ∧ r 10 = 0 ∧
        Link.AtPC text domain back 143 pc r (parsed v w m (repeatBody declared f n b))) s := by
  apply zstdMismatch entry ram link h source
  have := h.size
  have := f.bounds
  by_cases null : v 11 = 0
  · rw [prefixResult, if_pos null]; omega
  rw [repeatBody, (sizeField.shape small).result small null
    (by rw [RunForm.payloadLength]; omega)]
  split <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
