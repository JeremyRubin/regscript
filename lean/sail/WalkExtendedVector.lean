import WalkExtendedSimple

/-! The top bit of the JOIN count requests framing. The corresponding
bit in TRIM selects the one-byte form. LOADPATH has two operand bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions

private theorem joinCount (x : UInt8) : rv.mask x.toNat 127 = x.toNat % 128 :=
  (show ∀ i : Fin 256, rv.mask (UInt8.ofFin i).toNat 127 = (UInt8.ofFin i).toNat % 128
    by decide +kernel) x.toFin

private theorem trimWidth (x : UInt8) :
    (if x &&& 0x80 = 0 then 3 else 1) = trimCount rv x.toNat + 1 :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    (if b &&& 0x80 = 0 then 3 else 1) = trimCount rv b.toNat + 1
    by decide +kernel) x.toFin

theorem Shared.join (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+44) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (Opcode.join.frame k bs) := by
  have read := r.read code.join (.inr rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons b bs =>
    obtain ⟨n, t, c, live, field, _, back⟩ := read
    have mode := code.joinMode t
    rw [if_neg live.scan] at mode
    have next := back.then_tail r.exit_.image (by decide) mode
    let z := put (put t 10 b.toNat) 11 (rv.mask b.toNat 127)
    have done : Link.AtPC text domain s (n+1+3) (ext+166) z c := by
      apply next.then_segment r.exit_.image (by decide)
      rw [code.joinSize, live.addr (pos := 17) (by decide)]
      exact Link.Reaches.load (live.local (by decide)) field (Link.Reaches.tail _ _ _ _)
    change OperandStep _ _ _ _ _ _ _ _ (Wire.fixed (1+b.toNat%128) (b::bs))
    rw [Nat.add_comm 1]
    exact prepend b (r.skip done ((live.write 10 _ rfl).write 11 _ rfl) (joinCount b))

theorem Shared.trim (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+69) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (Opcode.trim.frame k bs) := by
  have read := r.read code.trim (.inr rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons b bs =>
    obtain ⟨n, t, c, live, field, _, back⟩ := read
    let y := put t 10 (rv.signed 8 b.toNat)
    have next : Link.AtPC text domain s (n+2) (ext+76) y c := by
      apply back.then_segment r.exit_.image (by decide)
      rw [code.trimMode, live.addr (pos := 1240) (by decide)]
      simp only [if_neg live.scan]
      exact Link.Reaches.load (live.local (by decide)) field (Link.Reaches.tail _ _ _ _)
    have done := next.then_tail r.exit_.image (by decide) (code.trimSize rv y)
    change OperandStep _ _ _ _ _ _ _ _
      (Wire.fixed (if b &&& 0x80 = 0 then 3 else 1) (b::bs))
    rw [trimWidth]
    exact prepend b (r.skip done
      ((((live.write 10 _ rfl).write 10 _ rfl).write 11 _ rfl).write 11 _ rfl) rfl)

theorem Shared.path (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+164) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (Opcode.loadPath.frame k bs) := by
  have mode := code.path w
  rw [if_neg h.scan] at mode
  have next := hit.then_tail r.exit_.image (by decide) mode
  exact r.skip (next.then_tail r.exit_.image (by decide) (code.pathSize rv w)) (h.write 11 _ rfl) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
