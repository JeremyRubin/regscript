import VerifierFetch
import ZstdBlockSequence
import ZstdBlockVerifier

/-! Release execution through the literal section. A nonzero sequence
  count reaches the general sequence decoder. A zero count selects
  emit_literals only for an exact, nonempty literal-only block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m a : RAM} {fuel pc : Nat}

def Rejected (domain : Nat → Prop) (s : Cpu) (fuel pc : Nat) (w : Registers) (m : RAM) :=
  ∃ t a, Preserved w t ∧ t 10 = 0 ∧
    (∀ i, i < sp w ∨ w 2 ≤ i → a i = m i) ∧ Link.AtPC text domain s (fuel+76) pc t a

private theorem rejectedAt {n : Nat} (h : Input domain w) (scratch : Scratch w m a)
    (bound : n ≤ 76)
    (reject : ∃ t, Preserved w t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+n) pc t a) :
    Rejected domain s fuel pc w m := by
  obtain ⟨t, same, result, back⟩ := reject
  have full := back.weaken (76-n)
  rw [show 76-n+(fuel+n) = fuel+76 by omega] at full
  exact ⟨t, a, same, result, scratch.outside h.space, full⟩

theorem zstdBlockTruncated (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (link : w 1 = address pc) (short : w 12 < headerBytes (byte w m)) :
    Rejected domain s fuel pc w m := by
  by_cases empty : w 12 = 0
  · obtain ⟨t, same, result, back⟩ :=
      zstd_block_entry.emptyInput verifier_image hit link (h.fits 1) empty
    have full := back.weaken 73
    rw [show 73+(fuel+3) = fuel+76 by omega] at full
    exact ⟨t, m, same, result, fun _ _ => rfl, full⟩
  exact rejectedAt (n := 44) h (tagMem.scratch w m) (by decide)
    (zstd_block_entry.truncated zstd_block_return verifier_image hit h link empty short)

theorem zstdBlockOverrun (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (link : w 1 = address pc) (raw : kind (byte w m) ≤ 1)
    (bad : w 14 < literalCount w m ∨ w 12 ≤ used w m) :
    Rejected domain s fuel pc w m := by
  by_cases short : w 12 < width w m
  · apply zstdBlockTruncated hit h link
    rw [headerBytes, if_neg (by omega)]
    exact short
  obtain ⟨r, regs, count, measured⟩ :=
    zstd_block_plain.measure zstd_block_entry verifier_image hit h raw (by omega)
  by_cases excess : w 14 < literalCount w m
  · have step := zstd_block_plain.limit rv r
    rw [regs.limit, count, if_pos excess] at step
    have fail := measured.then_tail verifier_image (by decide) step
    exact rejectedAt (n := 62) h (sized.scratch w m) (by decide)
      (zstd_block_return.rejectAt verifier_image h.toStack link fail regs.toFixed (sized.scratch w m))
  obtain ⟨t, kept, len, bytes, checked⟩ :=
    zstd_block_plain.payloadRoom verifier_image regs count measured (by omega)
  split at checked
  · exact rejectedAt (n := 66) h (sized.scratch w m) (by decide)
      (zstd_block_return.rejectAt verifier_image h.toStack link checked kept.toFixed (sized.scratch w m))
  have eq : used w m = w 12 := by unfold used at *; omega
  obtain ⟨next, fail⟩ := zstd_block_sequence.take verifier_image h
    (Nat.le_of_eq eq) kept len bytes checked
  rw [if_pos (by omega)] at fail
  exact rejectedAt (n := 70) h (prepared.scratch w m) (by decide)
    (zstd_block_return.rejectAt verifier_image h.toStack link fail next.toFixed (prepared.scratch w m))

theorem zstdBlockSequences (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (raw : kind (byte w m) ≤ 1)
    (limit : literalCount w m ≤ w 14) (room : used w m < w 12)
    (many : sequenceByte w m ≠ 0) :
    ∃ u, HeadRegs w m u ∧ Link.AtPC text domain s (fuel+57) (ZstdPC.block+135) u (prepared w m) := by
  obtain ⟨u, regs, go⟩ := zstd_block_sequence.readCount zstd_block_entry zstd_block_plain
    verifier_image hit h raw limit room
  rw [if_neg many] at go
  exact ⟨u, regs, go⟩

theorem zstdBlockNoSequences (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (link : w 1 = address pc) (raw : kind (byte w m) ≤ 1)
    (limit : literalCount w m ≤ w 14) (room : used w m < w 12)
    (last : sequenceByte w m = 0) :
    if w 12 ≠ used w m+1 ∨ literalCount w m = 0 then Rejected domain s fuel pc w m
    else ∃ u, EmitCall w m u ZstdPC.block ∧ Link.AtPC text domain s (fuel+65) ZstdPC.emit u (prepared w m) := by
  obtain ⟨r, regs, go⟩ := zstd_block_sequence.readCount zstd_block_entry zstd_block_plain
    verifier_image hit h raw limit room
  rw [if_pos last] at go
  obtain ⟨fixed, route⟩ := zstd_block_sequence.noSequences verifier_image regs go
  split
  · rw [if_pos (by omega)] at route
    have scratch := prepared.scratch w m
    exact rejectedAt (n := 76) h scratch (by decide)
      (zstd_block_return.finish verifier_image h.toStack link route fixed.toFixed
        (show 0 < 2^64 by decide) (fun i lo _ => scratch i (.inr lo)))
  rw [if_neg (by omega)] at route
  exact zstd_block_sequence.emitCall verifier_image h fixed route

/-- The emitter body must separately return with the ABI and the
  block's register save area intact. Its result is passed through. -/
theorem zstdBlockAfterEmit (h : Input domain w) (link : w 1 = address pc)
    (call : EmitCall w m t ZstdPC.block) (same : Preserved t u)
    (keep : ∀ i, sp w+744 ≤ i → i < w 2 → a i = prepared w m i)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+250) u a) :
    ∃ r, Preserved w r ∧ r 10 = u 10 ∧ Link.AtPC text domain s (fuel+18) pc r a := by
  have fits : u 10 < 2^64 := by
    obtain ⟨_, _, entry, _⟩ := hit
    obtain ⟨word, eq, _⟩ := entry.gprs ⟨9, by decide⟩
    change word.toNat = u 10 at eq
    rw [← eq]; exact word.isLt
  have step := zstd_block_sequence.done rv u
  rw [show rv.plus (u 10) 0 = u 10 from Nat.mod_eq_of_lt fits] at step
  have pop := hit.then_tail verifier_image (by decide) step
  exact zstd_block_return.finish verifier_image h.toStack link pop
    ((call.toFixed.keep same).keep (Preserved.put_reg _ 11 _ rfl)) fits
    (fun i lo hi => (keep i lo hi).trans (prepared.scratch w m i (.inr lo)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
