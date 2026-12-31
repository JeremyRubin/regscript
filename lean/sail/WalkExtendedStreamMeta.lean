import WalkExtendedStreamState

/-! The byte after a short output width encodes either a vector length
or a short count with a state selector. Codes above 199 are invalid. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

private theorem Shared.normal (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+404) w a)
    (h : Scan domain v u w pc p len start a m bs) (count : w 10 = b.toNat) :
    OperandStep text domain s v pc p len m (Wire.fixed (b.toNat%128) bs) := by
  have eq : rv.mask b.toNat 127 = b.toNat%128 :=
    (show ∀ i : Fin 256, rv.mask i.val 127 = i.val%128 by decide +kernel) b.toFin
  let z := put w 10 (b.toNat%128)
  let c := storeLE a 1 (buf v 1238) (rv.byte (b.toNat%128))
  have next : Link.AtPC text domain s (fuel+3) (ext+41) z c := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [code.normal, count, eq, h.addr (pos := 1238) (by decide)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact r.consume code next ((h.write 10 _ rfl).store _ (pos := 1238) (by decide)) rfl
    (by change b.toNat%128 < 256; omega)

private theorem rangeCheck (b : UInt8) :
    rv.plus 0 184 ≥ adjusted rv b.toNat ↔ 8 ≤ b.toNat ∧ b.toNat ≤ 192 :=
  (show ∀ i : Fin 256, rv.plus 0 184 ≥ adjusted rv i.val ↔ 8 ≤ i.val ∧ i.val ≤ 192
    by decide +kernel) b.toFin

private theorem Shared.choose (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+179) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (size : readLE a 1 (buf v 1237) = k+1)
    (field : readLE a 1 (buf v 1240) = b.toNat) (count : w 10 = b.toNat)
    (valid : b.toNat ≤ 199) :
    OperandStep text domain s v pc p len m (framed (b::bs) (metadataBytes k (b::bs))) := by
  let z := put w 11 (rv.right b.toNat 7)
  let c := storeLE a 1 (buf v 1239) (rv.byte (rv.right b.toNat 7))
  have next : Link.AtPC text domain s (fuel+3)
      (if b.toNat = 0 then ext+404 else ext+182) z c := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [code.flag, count, h.addr (pos := 1239) (by decide)]
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have scan : Scan domain v u z pc p len start c m bs :=
    (h.write 11 _ rfl).store _ (pos := 1239) (by decide)
  rw [metadataBytes]
  by_cases zero : b.toNat = 0
  · rw [if_pos zero] at next
    rw [if_pos (Or.inl zero)]
    exact prepend _ (r.normal code next scan count)
  rw [if_neg zero] at next
  have test := code.count rv z
  dsimp only at test
  rw [show z 10 = b.toNat from count] at test
  by_cases usual : 8 ≤ b.toNat ∧ b.toNat ≤ 192
  · rw [if_pos ((rangeCheck b).mpr usual)] at test
    rw [if_pos (Or.inr usual)]
    have path := next.then_tail r.exit_.image (by decide) test
    exact prepend _ (r.normal code path (((scan.write 11 _ rfl).write 11 _ rfl).write 12 _ rfl) count)
  rw [if_neg (mt (rangeCheck b).mp usual)] at test
  rw [if_neg (by omega), if_pos valid]
  have path := next.then_tail r.exit_.image (by decide) test
  have saved : readLE c 1 (buf v 1237) = k+1 :=
    (read_disjoint _ _ _ _ _ _ (by unfold buf; omega)).trans size
  have n : readLE c 1 (buf v 1240) = b.toNat :=
    (read_disjoint _ _ _ _ _ _ (by unfold buf; omega)).trans field
  exact step _ (r.state code path (((scan.write 11 _ rfl).write 11 _ rfl).write 12 _ rfl)
    saved n (by omega))

theorem Shared.metadata (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+171) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (size : readLE a 1 (buf v 1237) = k+1) :
    OperandStep text domain s v pc p len m (framed bs (metadataBytes k bs)) := by
  have read := r.read code.metadata (.inl rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons b bs =>
    obtain ⟨n, t, c, live, field, keep, back⟩ := read
    let z := put (put t 10 b.toNat) 11 (rv.plus 0 199)
    have next : Link.AtPC text domain s (n+3) (if 199 < b.toNat then ext+501 else ext+179) z c := by
      apply back.then_segment r.exit_.image (by decide)
      rw [code.limit, live.addr (pos := 1240) (by decide)]
      refine Link.Reaches.load (live.local (by decide)) field ?_
      dsimp only
      rw [show rv.plus 0 199 = 199 from rfl]
      split <;> exact Link.Reaches.tail _ _ _ _
    have scan : Scan domain v u z pc p len start c m bs :=
      (live.write 10 _ rfl).write 11 _ rfl
    by_cases valid : b.toNat ≤ 199
    · rw [if_neg (by omega)] at next
      exact r.choose code next scan ((keep 1237 (by decide) (by decide)).trans size) field rfl valid
    rw [if_pos (by omega)] at next
    rw [metadataBytes]
    rw [if_neg (by omega), if_neg valid]
    exact r.reject next scan.toLive

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
