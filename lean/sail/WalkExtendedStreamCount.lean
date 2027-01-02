import WalkExtendedStreamModel
import WalkExtendedStreamCode

/-! Accepted counts reach the same zero-output skip. Only an escaped
count of at least six is canonical in the explicit-state format. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

private theorem byte_eq (small : k < 256) : rv.mask k 255 = k := by
  have eq : ∀ n : Fin 256, rv.mask n.val 255 = n.val := by decide +kernel
  exact eq ⟨k, small⟩

theorem Shared.consume (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+43) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (count : w 10 = k) (small : k < 256) :
    OperandStep text domain s v pc p len m (Wire.fixed k bs) := by
  have mode := code.mode w
  rw [if_neg h.scan] at mode
  have size := code.size rv w
  rw [count, byte_eq small] at size
  have next := hit.then_tail r.exit_.image (by decide) mode
  exact r.skip (next.then_tail r.exit_.image (by decide) size) (h.write 11 _ rfl) rfl

theorem Shared.large (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+246) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (framed bs (longBytes bs)) := by
  have read := r.read code.large (.inl rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons x xs =>
    obtain ⟨n, t, c, live, field, _, back⟩ := read
    let z := put (put t 10 x.toNat) 11 (rv.plus 0 5)
    have next : Link.AtPC text domain s (n+3) (if 5 < x.toNat then ext+43 else ext+254) z c := by
      apply back.then_segment r.exit_.image (by decide)
      rw [code.long, live.addr (pos := 1238) (by decide)]
      refine Link.Reaches.load (live.local (by decide)) field ?_
      dsimp only
      rw [show rv.plus 0 5 = 5 from rfl]
      split <;> exact Link.Reaches.tail _ _ _ _
    have scan : Scan domain v u z pc p len start c m xs :=
      (live.write 10 _ rfl).write 11 _ rfl
    rw [longBytes]
    split
    · rw [if_pos (by omega)] at next
      exact prepend x (r.consume code next scan rfl x.toNat_lt)
    rw [if_neg (by omega)] at next
    exact r.reject (next.then_tail r.exit_.image (by decide) (code.reject z)) scan.toLive

private theorem count_eq (x : UInt8) (valid : 0 < x.toNat%8) :
    short rv x.toNat = x.toNat%8 - 1 := by
  have eq : rv.mask x.toNat 7 = x.toNat%8 :=
    (show ∀ i : Fin 256, rv.mask i.val 7 = i.val%8 by decide +kernel) x.toFin
  rw [short, eq]
  simp only [rv, add]
  omega

theorem Shared.simpleCount (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+240) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (field : readLE a 1 (buf v 1240) = b.toNat) (valid : 0 < b.toNat%8) :
    OperandStep text domain s v pc p len m
      (framed bs (if b.toNat%8 < 7 then some (b.toNat%8-1) else longBytes bs)) := by
  let z := put (put (put (put w 10 b.toNat) 10 (rv.mask b.toNat 7)) 10 (b.toNat%8-1)) 11 6
  let c := storeLE a 1 (buf v 1238) (rv.byte (b.toNat%8-1))
  have next : Link.AtPC text domain s (fuel+6)
      (if b.toNat%8-1 ≠ 6 then ext+43 else ext+246) z c := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [code.simple, h.addr (pos := 1240) (by decide), h.addr (pos := 1238) (by decide)]
    refine Link.Reaches.load (h.local (by decide)) field ?_
    dsimp only
    rw [count_eq b valid, show rv.plus 0 6 = 6 from rfl]
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have scan : Scan domain v u z pc p len start c m bs :=
    ((((h.write 10 _ rfl).write 10 _ rfl).write 10 _ rfl).write 11 _ rfl).store _
      (pos := 1238) (by decide)
  split
  · rw [if_pos (by omega)] at next
    exact r.consume code next scan rfl (by change b.toNat%8-1 < 256; omega)
  rw [if_neg (by omega)] at next
  exact r.large code next scan

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
