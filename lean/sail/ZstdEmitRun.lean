import VerifierFetch
import ZstdEmitVerifier
import ZstdEmitTransfer
import ZstdEmitReturn

/-! Execute the direct emitter through the checked return address.
  Memory calls explicitly expose their destination, byte or source,
  and length. Only nonoverlapping spans are admitted to memcpy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Destination (domain : Nat → Prop) (w : Registers) (dst : Nat) : Prop where
  bound : dst+w 13 ≤ 2^64
  mapped : Mapped domain (w 13) dst
  stack : w 2 ≤ dst
  away : dst+w 13 ≤ w 12 ∨ w 12+16 ≤ dst

variable {domain : Nat → Prop} {s : Cpu} {w : Registers}
  {m : RAM} {fuel dst src pc offset : Nat}

theorem zstdEmitInlineAt (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (h : Resident domain w m dst src 0 offset) (link : w 1 = address pc)
    (one : w 13 = 1) (mapped : Mapped domain 1 src)
    (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src)
    (bound : src+w 13 < 2^64) (output : Destination domain w (dst+offset)) :
    let after := storeLE (advancedAt w m offset) 1 (dst+offset) (m src).toNat
    ∃ t, Preserved w t ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+57) pc t
      (drained w (shifted w src after)) := by
  obtain ⟨u, fixed, len, done⟩ := zstd_emit_transfer.inlineByte zstd_emit_entry verifier_image
    hit h (by have := output.bound; omega) one mapped source away
  have := output.stack
  have := output.away
  obtain ⟨live, ptr⟩ := liveAfter (a := storeLE (advancedAt w m offset) 1 (dst+offset) (m src).toNat) h
    (fun _ lo hi => store_outside _ _ _ _ _ (by omega))
    (fun _ lo hi => store_outside _ _ _ _ _ (by omega))
  exact zstd_emit_return.afterCopy verifier_image h link fixed len bound live ptr done

theorem zstdEmitInline (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (h : Resident domain w m dst src 0) (link : w 1 = address pc)
    (one : w 13 = 1) (mapped : Mapped domain 1 src)
    (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src)
    (bound : src+w 13 < 2^64) (output : Destination domain w dst) :
    let after := storeLE (advanced w m) 1 dst (m src).toNat
    ∃ t, Preserved w t ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+57) pc t
      (drained w (shifted w src after)) := by
  have step := zstdEmitInlineAt hit h link one mapped source away bound output
  simpa only [Nat.add_zero, advancedAt, advanced] using step

theorem zstdEmitRle (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (h : Resident domain w m dst src 1 offset) (link : w 1 = address pc)
    (mapped : Mapped domain 1 src) (source : w 2 ≤ src)
    (away : src < w 11+8 ∨ w 11+12 ≤ src) (output : Destination domain w (dst+offset)) :
    let after := Link.fillBytes (advancedAt w m offset) (dst+offset) (m src).toNat (w 13)
    Link.ThroughFills text domain (fun back => ∃ t, Preserved w t ∧ t 10 = 1 ∧
      Link.AtPC text domain back 20 pc t (drained w after)) s := by
  obtain ⟨r, fixed, call, target, val, size, jump⟩ := zstd_emit_transfer.rleCall zstd_emit_entry
    verifier_image hit h mapped source away output.bound output.mapped
  apply Link.ThroughFills.call jump call
  intro back t ready ram same
  rw [target, val, size] at ram
  let after := Link.fillBytes (advancedAt w m offset) (dst+offset) (m src).toNat (w 13)
  have step : Link.AtPC text domain back 1 (ZstdPC.emit+357) t after := by
    apply verifier_image.segment (after := after) (v := t) (by decide) ready ram
    rw [← Verifier.code, zstd_emit_return.filled]
    exact Link.Reaches.tail _ _ _ _
  have := output.stack
  have := output.away
  have live := (liveAfter (a := after) h (fun _ lo hi => if_neg (by omega))
    (fun _ lo hi => if_neg (by omega))).1
  exact .done (zstd_emit_return.finish verifier_image h link (fixed.keep same) live step)

/-- memcpy and memmove have identical byte effects on disjoint spans.
  The memcpy call reads its source bytes from RAM after the spills
  and position update. -/
theorem zstdEmitRaw (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (h : Resident domain w m dst src 0 offset) (link : w 1 = address pc)
    (many : w 13 ≠ 1) (mapped : Mapped domain (w 13) src)
    (bound : src+w 13 < 2^64) (output : Destination domain w (dst+offset))
    (apart : src+w 13 ≤ dst+offset ∨ dst+offset+w 13 ≤ src) :
    let after := Link.moveBytes (advancedAt w m offset) (dst+offset) src (w 13)
    ∃ r, Link.AtPC text domain s (fuel+37) 49152 r (advancedAt w m offset) ∧
      Link.MoveCall domain r (ZstdPC.emit+354) ∧ r 10 = dst+offset ∧ r 11 = src ∧ r 12 = w 13 ∧
      (r 11+r 12 ≤ r 10 ∨ r 10+r 12 ≤ r 11) ∧
      (∃ back t, Ready back t (ptr (ZstdPC.emit+354)) ∧ Covers back after domain ∧ Restores r t ∧ t 10 = dst+offset) ∧
      ∀ back t, Ready back t (ptr (ZstdPC.emit+354)) → Covers back after domain → Restores r t →
        ∃ u, Preserved w u ∧ u 10 = 1 ∧
          Link.AtPC text domain back 22 pc u (drained w (shifted w src after)) := by
  have fit : dst+offset < 2^64 := by have := h.positive; have := output.bound; omega
  obtain ⟨r, fixed, ret, target, data, len, n, jump⟩ :=
    zstd_emit_transfer.rawCall zstd_emit_entry verifier_image hit h fit many
  refine ⟨r, jump, ?_, target, data, len, ?_, ?_, ?_⟩
  · refine ⟨ret, ?_, ?_, ?_, ?_⟩
    · rw [target, len]; exact output.bound
    · rw [target, len]; exact output.mapped
    · rw [data, len]; omega
    rw [data, len]; exact mapped
  · rw [target, data, len]; exact apart
  · have witness := jump.hostReturn (Link.moveBytes (advancedAt w m offset) (dst+offset) src (w 13)) fit
    rw [ret] at witness
    exact witness
  intro back t ready ram same
  let after := Link.moveBytes (advancedAt w m offset) (dst+offset) src (w 13)
  have := output.stack
  have := output.away
  obtain ⟨live, pointer⟩ := liveAfter (a := after) h (fun _ lo hi => if_neg (by omega))
    (fun _ lo hi => if_neg (by omega))
  let u := put (put t 10 src) 10 (src+w 13)
  have go : Link.AtPC text domain back 3 (ZstdPC.emit+357) u (shifted w src after) := by
    apply verifier_image.segment (v := u) (after := shifted w src after) (by decide) ready ram
    rw [← Verifier.code, zstd_emit_return.copied, (fixed.keep same).lit,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
    refine Link.Reaches.load (fun i lo hi => h.literals i lo (by omega)) pointer ?_
    dsimp only
    rw [(same 18 (by decide) rfl).trans n,
      show rv.plus src (w 13) = src+w 13 from Nat.mod_eq_of_lt bound]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have := h.separate
  apply zstd_emit_return.finish verifier_image h link
    (((fixed.keep same).temp 10 src rfl).temp 10 _ rfl) _ go
  refine ⟨?_, (read_same _ _ ?_).trans live.count⟩
  · intro i lo hi
    rw [shifted, store_outside _ _ _ _ _ (by omega), live.stack i lo hi]
  exact fun i lo hi => store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
