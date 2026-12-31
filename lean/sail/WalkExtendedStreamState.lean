import WalkExtendedStreamCount

/-! In the explicit-state format a negative flag selects finalization.
The literal IV is reserved there. UPDATE requires width one. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

private theorem flagChecks (x : UInt8) :
    (rv.signed 8 x.toNat = rv.plus 0 (2^64-96) ↔ 128 ≤ x ∧ x &&& 127 = 32) ∧
    (rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0 ↔ 128 ≤ x) :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    (rv.signed 8 b.toNat = rv.plus 0 (2^64-96) ↔ 128 ≤ b ∧ b &&& 127 = 32) ∧
    (rv.signedKey (rv.signed 8 b.toNat) < rv.signedKey 0 ↔ 128 ≤ b)
    by decide +kernel) x.toFin

private theorem Shared.updateWidth (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+195) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (size : readLE a 1 (buf v 1237) = k+1)
    (field : readLE a 1 (buf v 1240) = b.toNat) (valid : 0 < b.toNat%8) :
    OperandStep text domain s v pc p len m
      (framed bs (if k = 0 then
        (if b.toNat%8 < 7 then some (b.toNat%8-1) else longBytes bs) else none)) := by
  let z := put (put w 10 (k+1)) 11 (rv.plus 0 1)
  have next : Link.AtPC text domain s (fuel+3) (if k+1 ≠ 1 then ext+501 else ext+198) z a := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [code.update, h.addr (pos := 1237) (by decide)]
    refine Link.Reaches.load (h.local (by decide)) size ?_
    dsimp only
    rw [show rv.plus 0 1 = 1 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have scan : Scan domain v u z pc p len start a m bs := (h.write 10 _ rfl).write 11 _ rfl
  split
  · rw [if_neg (by omega)] at next
    exact r.simpleCount code next scan field valid
  rw [if_pos (by omega)] at next
  exact r.reject next scan.toLive

theorem Shared.state (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+186) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (size : readLE a 1 (buf v 1237) = k+1)
    (field : readLE a 1 (buf v 1240) = b.toNat) (valid : 0 < b.toNat%8) :
    OperandStep text domain s v pc p len m (framed bs (stateBytes k b.toNat bs)) := by
  have read := r.read code.state (.inl rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons x xs =>
    obtain ⟨n, t, c, live, flag, keep, back⟩ := read
    let z := put (put t 10 (rv.signed 8 x.toNat)) 11 (rv.plus 0 (2^64-96))
    have next : Link.AtPC text domain s (n+3)
        (if 128 ≤ x ∧ x &&& 127 = 32 then ext+501 else ext+194) z c := by
      apply back.then_segment r.exit_.image (by decide)
      rw [code.iv, live.addr (pos := 1236) (by decide)]
      refine Link.Reaches.load (live.local (by decide)) flag ?_
      dsimp only
      simp only [(flagChecks x).1]
      split <;> exact Link.Reaches.tail _ _ _ _
    have scan : Scan domain v u z pc p len start c m xs := (live.write 10 _ rfl).write 11 _ rfl
    have saved := (keep 1240 (by decide) (by decide)).trans field
    rw [stateBytes, validState]
    have rel : (x < 128) ↔ ¬ 128 ≤ x :=
      (show ∀ i : Fin 256, UInt8.ofFin i < 128 ↔ ¬ 128 ≤ UInt8.ofFin i
        by decide +kernel) x.toFin
    by_cases iv : 128 ≤ x ∧ x &&& 127 = 32
    · rw [if_pos iv] at next
      rw [if_neg (fun lt => rel.mp lt iv.1), iv.2, if_neg (by decide)]
      exact r.reject next scan.toLive
    rw [if_neg iv] at next
    have sign := code.sign rv z
    simp only [show z 10 = rv.signed 8 x.toNat from rfl, (flagChecks x).2] at sign
    by_cases neg : 128 ≤ x
    · rw [if_pos neg] at sign
      have ok : x &&& 127 ≠ 32 := fun eq => iv ⟨neg, eq⟩
      rw [if_neg (fun lt => rel.mp lt neg), if_pos (decide_eq_true ok)]
      exact step x (r.simpleCount code (next.then_tail r.exit_.image (by decide) sign) scan saved valid)
    rw [if_neg neg] at sign
    rw [if_pos (rel.mpr neg)]
    have out := r.updateWidth code (next.then_tail r.exit_.image (by decide) sign) scan
      ((keep 1237 (by decide) (by decide)).trans size) saved valid
    have result := step x out
    by_cases zero : k = 0 <;> simp [zero] at result ⊢ <;> exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
