import Zstd.Paged.LiteralPlainVerifier
import Zstd.Paged.LiteralPlainBytes
import Zstd.Sequence.StatesBits

/-! Both plain paths decrement the remaining symbol count. The raw
    path first reloads and advances the pointer after the transfer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {src total tag fuel : Nat}

theorem plainCode : PlainCode (loadLinked text 0) ZstdPC.emit := zstd_paged_literal_plain

def Done (domain : Nat → Prop) (u : Registers) (m : RAM) (src total tag : Nat) (s : Cpu) :=
  ∃ k v, Restores u v ∧ Link.AtPC text domain s k (ZstdPC.emit+206) v (plainRAM u m src total tag)

theorem drain (h : PlainInput domain u m src total tag) (same : Restores u v)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+203) v (plainData u m src tag)) :
    Done domain u m src total tag s := by
  have := h.above
  have := h.small
  have len : readLE (plainData u m src tag) 4 (u 9+12) = total :=
    (read_same _ _ (fun i lo hi => plainData.outside _ _ _ _ i (by omega) (by omega))).trans h.count
  let w := put (put v 10 total) 10 (total-u 20)
  refine ⟨fuel+3,w,?_,?_⟩
  · intro i free quiet
    have non : i ≠ 10 := by simp [volatile] at quiet; omega
    simp only [w,put,non,↓reduceIte,same i free quiet]
  apply hit.then_segment verifier_image (by decide)
  rw [plainCode.drain,same 9 (by decide) rfl,h.desc.addr 12 (by decide)]
  refine Link.Reaches.load (h.desc.slot 12 (by decide)) len ?_
  dsimp only
  rw [same 20 (by decide) rfl,show rv.signed 32 total = total from if_pos h.small,
    Block.wordDifference h.fits h.small,
    show rv.low (total-u 20) = total-u 20 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem afterRaw (h : PlainInput domain u m src total 0) (same : Restores u v)
    (size : v 10 = u 20) (hit : Link.AtPC text domain s fuel (ZstdPC.emit+200) v
      (Link.moveBytes m (u 11+u 10) src (u 20))) :
    Done domain u m src total 0 s := by
  have := h.above
  have := h.desc.fits
  have load : readLE (Link.moveBytes m (u 11+u 10) src (u 20)) 8 (u 9) = src :=
    (read_same _ _ (fun i lo hi => if_neg (by omega))).trans h.pointer
  let w := put (put v 11 src) 10 (src+u 20)
  have keep : Restores u w := by
    intro i free quiet
    have non : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [w,put,non,↓reduceIte,same i free quiet]
  apply drain h keep (fuel := fuel+3)
  apply hit.then_segment verifier_image (by decide)
  rw [plainCode.advance,same 9 (by decide) rfl,h.desc.addr 0 (by decide),size]
  refine Link.Reaches.load (fun i lo hi => h.desc.mapped i lo (by omega)) load ?_
  rw [show rv.plus src (u 20) = src+u 20 from Nat.mod_eq_of_lt (h.raw rfl).1]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem rawOne (h : PlainInput domain u m src total 0) (same : Preserved u v)
    (dst : v 10 = u 11+u 10) (source : v 11 = src) (one : u 20 = 1)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+88) v m) :
    Done domain u m src total 0 s := by
  have := h.room
  have := (h.raw rfl).1
  let w := put (put v 11 (m src).toNat) 10 1
  have keep : Restores u w := by
    intro i _ quiet
    have non : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [w,put,non,↓reduceIte,same i quiet]
  have data : Mapped domain 1 src := by rw [← one]; exact h.source
  have load : readLE m 1 src = (m src).toNat := by simp [readLE]
  have ready : Link.AtPC text domain s (fuel+4) (ZstdPC.emit+200) w
      (storeLE m 1 (u 11+u 10) (m src).toNat) := by
    apply hit.then_segment verifier_image (by decide)
    rw [plainCode.byte,source,show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load data load ?_
    rw [dst,show rv.plus (u 11+u 10) 0 = u 11+u 10 from Nat.mod_eq_of_lt (by omega),
      show rv.byte (m src).toNat = (m src).toNat from Nat.mod_eq_of_lt (m src).toNat_lt]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have bytes : storeLE m 1 (u 11+u 10) (m src).toNat = Link.moveBytes m (u 11+u 10) src (u 20) := by
    funext i
    rw [one,Link.moveBytes]
    by_cases eq : i = u 11+u 10
    · subst i
      rw [if_pos (by omega)]
      simp [storeLE]
    rw [if_neg (by omega)]
    exact store_outside _ _ _ _ _ (by omega)
  rw [bytes] at ready
  exact afterRaw h keep one.symm ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
