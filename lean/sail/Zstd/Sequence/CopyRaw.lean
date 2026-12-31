import VerifierFetch
import Zstd.Sequence.CopyRawVerifier
import Link.Effects
import Link.Memory

/-! The one-byte store and disjoint memcpy produce the same memory
    update. Both leave the raw source advanced by the literal length.
    The common tail deducts this length for both raw and RLE commands. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure RawCopy (domain : Nat → Prop) (w : Registers) (m : RAM) (dst src n : Nat) : Prop where
  stack : w 2+112 ≤ 2^64
  frame : Mapped domain 112 (w 2)
  pointer : w 19 = src
  target : readLE m 8 (w 2+24) = dst
  high : readLE m 8 (w 2+32) = n*2^32
  positive : 0 < n
  data : w 2+112 ≤ src
  above : w 2+112 ≤ dst
  bound : src+n < 2^64
  room : dst+n ≤ 2^64
  source : Mapped domain n src
  output : Mapped domain n dst
  apart : dst+n ≤ src ∨ src+n ≤ dst

def copyRawRAM (w : Registers) (m : RAM) (dst src n : Nat) :=
  storeLE (Link.moveBytes (storeLE m 8 (w 2+8) n) dst src n) 8 (w 2+96) (src+n)

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {fuel dst src n : Nat}

theorem copyRawRAM.outside (w : Registers) (m : RAM) (dst src n i : Nat)
    (spill : i < w 2+8 ∨ w 2+16 ≤ i) (pointer : i < w 2+96 ∨ w 2+104 ≤ i)
    (out : i < dst ∨ dst+n ≤ i) : copyRawRAM w m dst src n i = m i := by
  rw [copyRawRAM, store_outside _ _ _ _ _ pointer, Link.moveBytes, if_neg (by omega),
    store_outside _ _ _ _ _ spill]

theorem RawCopy.targetAfter (h : RawCopy domain w m dst src n) :
    readLE (copyRawRAM w m dst src n) 8 (w 2+24) = dst := by
  have := h.above
  exact (read_same _ _ (fun i lo hi =>
    copyRawRAM.outside _ _ _ _ _ i (by omega) (by omega) (by omega))).trans h.target

theorem RawCopy.read (h : RawCopy domain w m dst src n) (i : Nat) (inside : i < n) :
    copyRawRAM w m dst src n (dst+ i) = m (src+ i) := by
  have := h.above
  have := h.data
  rw [copyRawRAM, store_outside _ _ _ _ _ (by omega), Link.moveBytes.read i inside,
    store_outside _ _ _ _ _ (by omega)]

private theorem copyCode : CopyRawCode (loadLinked text 0) ZstdPC.block := zstd_sequence_copy_raw

private theorem RawCopy.advance (h : RawCopy domain w m dst src n) (same : Restores w t) :
    Link.Reaches domain (runSegment (loadLinked text 0) rv 3 (ZstdPC.block+1362) t)
      (Link.moveBytes (storeLE m 8 (w 2+8) n) dst src n)
      ⟨address (ZstdPC.block+1365),put (put t 10 n) 10 (src+n),copyRawRAM w m dst src n⟩ := by
  have := h.stack
  have := h.above
  have := h.bound
  have len : readLE (Link.moveBytes (storeLE m 8 (w 2+8) n) dst src n) 8 (w 2+8) = n := by
    refine Eq.trans (read_same 8 _ ?_) (read_store m 8 (w 2+8) n (by omega))
    exact fun _ lo hi => if_neg (by omega)
  rw [copyCode.advance, same 2 (by decide) rfl,
    show rv.plus (w 2) 8 = w 2+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.frame i (by omega) (by omega)) len ?_
  dsimp only
  rw [same 19 (by decide) rfl, h.pointer,
    show rv.plus src n = src+n from Nat.mod_eq_of_lt h.bound,
    show rv.plus (w 2) 96 = w 2+96 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

private theorem keepAdvance (same : Restores w t) (src n : Nat) :
    Restores w (put (put t 10 n) 10 (src+n)) := by
  intro i free quiet
  have keep := (Preserved.put_reg t 10 n rfl).trans (Preserved.put_reg _ 10 (src+n) rfl)
  exact (keep i quiet).trans (same i free quiet)

private theorem RawCopy.inline (h : RawCopy domain w m dst src 1)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1238) w m) :
    ∃ t, Restores w t ∧ Link.AtPC text domain s (fuel+9) (ZstdPC.block+1365) t
      (copyRawRAM w m dst src 1) := by
  have := h.stack
  have := h.bound
  have := h.room
  have := h.above
  have := h.data
  let t := put (put (put w 11 (m src).toNat) 10 dst) 10 1
  have same : Restores w t := by
    intro i _ quiet
    exact (((Preserved.put_reg w 11 (m src).toNat rfl).trans
      (Preserved.put_reg _ 10 dst rfl)).trans (Preserved.put_reg _ 10 1 rfl)) i quiet
  have hit' : Link.AtPC text domain s (fuel+6) (ZstdPC.block+1362) t
      (storeLE (storeLE m 1 dst (m src).toNat) 8 (w 2+8) 1) := by
    apply hit.then_segment verifier_image (by decide)
    rw [copyCode.byte, h.pointer, show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load h.source (show readLE m 1 src = (m src).toNat by simp [readLE]) ?_
    rw [show rv.plus (w 2) 24 = w 2+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.frame i (by omega) (by omega)) h.target ?_
    rw [show rv.plus dst 0 = dst from Nat.mod_eq_of_lt (by omega),
      show rv.byte (m src).toNat = (m src).toNat from Nat.mod_eq_of_lt (m src).toNat_lt,
      show rv.plus (w 2) 8 = w 2+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  have bytes : storeLE (storeLE m 1 dst (m src).toNat) 8 (w 2+8) 1 =
      Link.moveBytes (storeLE m 8 (w 2+8) 1) dst src 1 := by
    funext i
    by_cases eq : i = dst
    · subst i
      rw [store_outside _ _ _ _ _ (by omega), Link.moveBytes, if_pos (by omega),
        store_outside m 8 (w 2+8) 1 (src+(dst-dst)) (by omega)]
      simp [storeLE]
    rw [Link.moveBytes, if_neg (by omega)]
    simp only [storeLE, if_neg eq]
  rw [bytes] at hit'
  exact ⟨_,keepAdvance same src 1,hit'.then_segment verifier_image (by decide) (h.advance same)⟩

private theorem RawCopy.call (h : RawCopy domain w m dst src n)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1355) w m) :
    ∃ t, Restores w t ∧ t 10 = dst ∧ t 11 = src ∧ t 12 = n ∧
      Link.CopyCall domain t (ZstdPC.block+1362) ∧
      Link.AtPC text domain s (fuel+7) 49152 t (storeLE m 8 (w 2+8) n) := by
  have := h.stack
  have := h.bound
  let r := put (put (put (put w 10 (n*2^32)) 12 n) 10 dst) 11 src
  have prep : Link.AtPC text domain s (fuel+5) (ZstdPC.block+1360) r (storeLE m 8 (w 2+8) n) := by
    apply hit.then_segment verifier_image (by decide)
    rw [copyCode.args, show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.frame i (by omega) (by omega)) h.high ?_
    rw [show rv.plus (w 2) 24 = w 2+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.frame i (by omega) (by omega)) h.target ?_
    dsimp only
    have shr : rv.right (n*2^32) 32 = n := by
      change (n*2^32) >>> 32 = n
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]
    rw [shr, h.pointer, show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 2) 8 = w 2+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have called := prep.then_tail verifier_image (by decide) (Replay.direct_call copyCode.memcpy _)
  refine ⟨_,?_,rfl,rfl,rfl,⟨⟨rfl,h.room,h.output,by change src+n ≤ _; omega,h.source⟩,h.apart⟩,called⟩
  intro i free quiet
  rw [put, if_neg free]
  exact ((((Preserved.put_reg w 10 (n*2^32) rfl).trans (Preserved.put_reg _ 12 n rfl)).trans
    (Preserved.put_reg _ 10 dst rfl)).trans (Preserved.put_reg _ 11 src rfl)) i quiet

theorem zstdCopyRaw
    (hit : Link.AtPC text domain s fuel (if n ≠ 1 then ZstdPC.block+1355 else ZstdPC.block+1238) w m)
    (h : RawCopy domain w m dst src n) :
    Link.ThroughMemory text domain (fun back => ∃ k t, Restores w t ∧
      Link.AtPC text domain back k (ZstdPC.block+1365) t (copyRawRAM w m dst src n)) s := by
  split at hit
  · obtain ⟨r, same, target, source, len, valid, called⟩ := h.call hit
    apply Link.ThroughMemory.copy called valid
    intro back t ready ram restored
    rw [target, source, len] at ram
    have keep : Restores w t := fun i f q => (restored i f q).trans (same i f q)
    refine .done ⟨3,_,keepAdvance keep src n,?_⟩
    exact verifier_image.segment (by decide) ready ram (h.advance keep)
  rename_i one
  have : n = 1 := by omega
  subst n
  exact .done ⟨_,h.inline hit⟩

theorem zstdCopyDone (hit : Link.AtPC text domain s fuel (ZstdPC.block+1365) w m)
    (stack : w 2+112 ≤ 2^64) (frame : Mapped domain 112 (w 2))
    (target : readLE m 8 (w 2+24) = dst) (enough : w 22 ≤ w 24) (small : w 24 < 2^31) :
    ∃ r, Preserved w r ∧ r 12 = dst ∧ Link.AtPC text domain s (fuel+3) (ZstdPC.block+1368) r
      (storeLE m 4 (w 2+108) (w 24 - w 22)) := by
  let left := rv.subWord (w 24) (w 22)
  have low : rv.low left = w 24 - w 22 := by
    change subw _ _ % 2^32 = _
    unfold subw sx
    split <;> omega
  have dest : readLE (storeLE m 4 (w 2+108) (w 24 - w 22)) 8 (w 2+24) = dst :=
    (read_same _ _ (fun _ lo hi => store_outside _ _ _ _ _ (by omega))).trans target
  refine ⟨_,(Preserved.put_reg w 10 left rfl).trans (Preserved.put_reg _ 12 dst rfl),rfl,?_⟩
  apply hit.then_segment verifier_image (by decide)
  rw [copyCode.finish]
  dsimp only
  rw [show rv.plus (w 2) 108 = w 2+108 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 2) 24 = w 2+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store low (Link.Reaches.load
    (fun i lo hi => frame i (by omega) (by omega)) dest (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
