import Zstd.Paged.LiteralPlainEnd

/-! Raw and repeated page fragments. For both memory calls, every
    allowed register file on return reaches the same memory. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {src total tag fuel : Nat}

namespace Literal

private theorem rawMany (h : PlainInput domain u m src total 0) (same : Preserved u v)
    (dst : v 10 = u 11+u 10) (source : v 11 = src)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+196) v m) :
    Link.ThroughMemory text domain (Done domain u m src total 0) s := by
  have := h.small
  have := h.fits
  have bound := (h.raw rfl).1
  have prep := plainCode.copy rv v
  rw [same 20 rfl,show rv.plus (u 20) 0 = u 20 from Nat.mod_eq_of_lt (by omega)] at prep
  have start := hit.then_tail verifier_image (by decide) prep
  have call := start.then_tail verifier_image (by decide) (Replay.direct_call plainCode.memcpy _)
  let w := put (put v 12 (u 20)) 1 (address (ZstdPC.emit+199))
  have held : Restores u w := by
    intro i free quiet
    have non : i ≠ 12 := by simp [volatile] at quiet; omega
    simp only [w,put,free,non,↓reduceIte,same i quiet]
  have valid : Link.CopyCall domain w (ZstdPC.emit+199) := by
    refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
    · change v 10+u 20 ≤ _
      rw [dst]
      exact h.room
    · change Mapped domain (u 20) (v 10)
      rw [dst]
      exact h.target
    · change v 11+u 20 ≤ _
      omega
    · change Mapped domain (u 20) (v 11)
      rw [source]
      exact h.source
    change v 10+u 20 ≤ v 11 ∨ v 11+u 20 ≤ v 10
    rw [dst,source]
    exact (h.raw rfl).2
  apply Link.ThroughMemory.copy call valid
  intro back t ready ram restored
  change Covers back (Link.moveBytes m (v 10) (v 11) (u 20)) domain at ram
  rw [dst,source] at ram
  have keep : Restores u t := fun i ne quiet => (restored i ne quiet).trans (held i ne quiet)
  let a := Link.moveBytes m (u 11+u 10) src (u 20)
  have copied : Link.AtPC text domain back 1 (ZstdPC.emit+200) (put t 10 (u 20)) a := by
    apply verifier_image.segment (after := a) (v := put t 10 (u 20)) (by decide) ready ram
    rw [plainCode.copied,keep 20 (by decide) rfl,show rv.plus (u 20) 0 = u 20
      from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.tail _ _ _ _
  exact .done (afterRaw h (fun i ne quiet =>
    (Preserved.put_reg _ 10 _ rfl i quiet).trans (keep i ne quiet)) rfl copied)

theorem raw (h : PlainInput domain u m src total 0) (same : Preserved u v)
    (dst : v 10 = u 11+u 10) (hit : Link.AtPC text domain s fuel (ZstdPC.emit+86) v m) :
    Link.ThroughMemory text domain (Done domain u m src total 0) s := by
  have path : Link.AtPC text domain s (fuel+2)
      (if u 20 ≠ 1 then ZstdPC.emit+196 else ZstdPC.emit+88) (put v 11 src) m := by
    apply hit.then_segment verifier_image (by decide)
    rw [plainCode.raw,same 9 rfl,h.desc.addr 0 (by decide)]
    refine Link.Reaches.load (fun i lo hi => h.desc.mapped i lo (by omega)) h.pointer ?_
    dsimp only
    rw [same 20 rfl,same 21 rfl,h.one]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held := same.trans (Preserved.put_reg v 11 src rfl)
  split at path
  · exact rawMany h held dst rfl path
  exact .done (rawOne h held dst rfl (by omega) path)

theorem repeated (h : PlainInput domain u m src total 1) (same : Preserved u v)
    (dst : v 10 = u 11+u 10) (one : v 12 = 1)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+79) v m) :
    Link.ThroughMemory text domain (Done domain u m src total 1) s := by
  have := h.small
  have := h.fits
  have bound : src < 2^64 := h.pointer ▸ read_fits _ 8 _
  have code : DispatchCode (loadLinked text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  have branch := code.kind rv v
  rw [one,same 21 rfl,h.one,if_neg (by simp)] at branch
  have start := hit.then_tail verifier_image (by decide) branch
  let r := put (put (put v 11 src) 11 (m src).toNat) 12 (u 20)
  have prep : Link.AtPC text domain s (fuel+4) (ZstdPC.emit+83) r m := by
    apply start.then_segment verifier_image (k := 3) (by decide)
    rw [plainCode.fill,same 9 rfl,h.desc.addr 0 (by decide)]
    refine Link.Reaches.load (fun i lo hi => h.desc.mapped i lo (by omega)) h.pointer ?_
    rw [show rv.plus src 0 = src from Nat.mod_eq_of_lt bound]
    have load : readLE m 1 src = (m src).toNat := by simp [readLE]
    refine Link.Reaches.load (show Mapped domain 1 src from h.source) load ?_
    rw [same 20 rfl,show rv.plus (u 20) 0 = u 20 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let w := put r 1 (address (ZstdPC.emit+85))
  have call := prep.then_tail verifier_image (by decide) (Replay.direct_call plainCode.memset _)
  have held : Restores u w := by
    intro i free quiet
    have non : i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
    simp only [w,r,put,free,non,↓reduceIte,same i quiet]
  have valid : Link.FillCall domain w (ZstdPC.emit+85) := by
    refine ⟨rfl,?_,?_⟩
    · change v 10+u 20 ≤ _
      rw [dst]
      exact h.room
    change Mapped domain (u 20) (v 10)
    rw [dst]
    exact h.target
  apply Link.ThroughMemory.fill call valid
  intro back t ready ram restored
  change Covers back (Link.fillBytes m (v 10) (m src).toNat (u 20)) domain at ram
  rw [dst] at ram
  have done : Link.AtPC text domain back 1 (ZstdPC.emit+203) t (plainData u m src 1) := by
    apply verifier_image.segment (after := plainData u m src 1) (v := t) (by decide) ready ram
    rw [plainCode.filled]
    exact Link.Reaches.tail _ _ _ _
  exact .done (drain h (fun i ne quiet => (restored i ne quiet).trans (held i ne quiet)) done)

end Literal

theorem literalPlain (hit : Link.AtPC text domain s fuel (ZstdPC.emit+76) u m)
    (h : PlainInput domain u m src total tag) :
    Link.ThroughMemory text domain (fun back => ∃ k v, Restores u v ∧
      Link.AtPC text domain back k (ZstdPC.emit+206) v (plainRAM u m src total tag)) s := by
  have := h.room
  have := h.live
  have := h.plain
  obtain ⟨same,start⟩ := Literal.gate hit h.desc h.kind (by omega) (by omega)
  split at start <;> rename_i kind
  · subst tag
    exact Literal.raw h same rfl start
  have one : tag = 1 := by omega
  subst tag
  exact Literal.repeated h same rfl rfl start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
