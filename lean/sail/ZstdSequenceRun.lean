import ZstdSequenceModes
import ZstdSequenceVerifier
import ZstdBlockRun

/-! Execute from compressed_block through the first sequence-table
  invocation. Rejections before the mode load need no readable Frame.
  The extra fuel in Rejected accounts for the longer sequence paths. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m a : RAM} {fuel pc : Nat}

private theorem rejectedCount (h : Input domain w) (link : w 1 = address pc)
    (fixed : Fixed w t) (scratch : Scratch w m a)
    (hit : Link.AtPC text domain s (fuel+94) (ZstdPC.block+502) t a) :
    Rejected domain s (fuel+35) pc w m := by
  obtain ⟨u, same, status, returned⟩ :=
    zstd_block_return.rejectAt verifier_image h.toStack link hit fixed scratch
  exact ⟨u, a, same, status, scratch.outside h.space, returned⟩

theorem zstdBlockCount (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (link : w 1 = address pc) (raw : kind (byte w m) ≤ 1)
    (limit : literalCount w m ≤ w 14) (small : w 14 ≤ 131072)
    (room : used w m < w 12) (many : sequenceByte w m ≠ 0) :
    if w 12 ≤ modeIndex w m ∨ sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m then
      Rejected domain s (fuel+35) pc w m
    else ∃ t, HasModes w m t ∧ Link.AtPC text domain s (fuel+86) (ZstdPC.block+149) t (prepared w m) := by
  obtain ⟨t, head, ready⟩ := zstdBlockSequences hit h raw limit room many
  have parsed := zstd_block_count.parse verifier_image h room head ready
  by_cases short : w 12 < modeIndex w m
  · rw [if_pos short] at parsed
    obtain ⟨u, fixed, failed⟩ := parsed
    rw [if_pos (by omega)]
    apply rejectedCount h link fixed (prepared.scratch w m)
    have full := failed.weaken 18
    rw [show 18+(fuel+57+19) = fuel+94 by omega] at full
    exact full
  rw [if_neg short] at parsed
  obtain ⟨u, count, atRoom⟩ := parsed
  obtain ⟨regs, checked⟩ := zstd_block_count.check verifier_image count limit small atRoom
  split
  · rw [if_pos (by omega)] at checked
    apply rejectedCount h link regs.toFixed (prepared.scratch w m)
    have full := checked.weaken 8
    rw [show 8+(fuel+57+19+10) = fuel+94 by omega] at full
    exact full
  rw [if_neg (by omega)] at checked
  exact ⟨_, regs, checked⟩

theorem zstdBlockSequenceHeader (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : Input domain w) (link : w 1 = address pc) (raw : kind (byte w m) ≤ 1)
    (limit : literalCount w m ≤ w 14) (small : w 14 ≤ 131072)
    (room : used w m < w 12) (many : sequenceByte w m ≠ 0)
    (frame : Mapped domain 8 (w 10)) (above : w 2 ≤ w 10) :
    if w 12 ≤ modeIndex w m ∨ sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m ∨
        modeByte w m%4 ≠ 0 then Rejected domain s (fuel+35) pc w m
    else ∃ t, FirstTable w m t ZstdPC.block ∧
      Link.AtPC text domain s (fuel+102) ZstdPC.table t (tableRAM w m) := by
  have run := zstdBlockCount hit h link raw limit small room many
  split at run
  · rw [if_pos (by omega)]
    exact run
  obtain ⟨t, regs, ready⟩ := run
  obtain ⟨u, args, step⟩ := zstd_block_count.readModes verifier_image h regs (by omega)
    frame above ready
  split
  · rw [if_pos (by omega)] at step
    exact rejectedCount h link args.toFixed (tableRAM.scratch w m) step
  rw [if_neg (by omega)] at step
  exact zstd_block_count.firstCall verifier_image h args step

theorem zstdBlockAfterFirstTable (h : Input domain w) (link : w 1 = address pc)
    (call : FirstTable w m t ZstdPC.block) (same : Preserved t u)
    (keep : ∀ i, sp w+744 ≤ i → i < w 2 → a i = tableRAM w m i)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+165) u a) :
    if u 10 = 0 then ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+18) pc r a
    else Link.AtPC text domain s (fuel+1) (ZstdPC.block+166) u a := by
  have test := zstd_block_count.failed rv u
  split
  · rw [if_pos (by assumption)] at test
    have failed := hit.then_tail verifier_image (by decide) test
    have pop := failed.then_tail verifier_image (by decide) (zstd_block_return.reject _ _)
    exact zstd_block_return.finish verifier_image h.toStack link pop
      ((call.toFixed.keep same).keep (Preserved.put_reg _ 11 _ rfl)) (show 0 < 2^64 by decide)
      (fun i lo hi => (keep i lo hi).trans (tableRAM.scratch w m i (.inr lo)))
  rw [if_neg (by assumption)] at test
  exact hit.then_tail verifier_image (by decide) test

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
