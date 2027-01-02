import WalkExtendedSimple
import TxGetIndex

/-! TXGET distinguishes unknown selectors from malformed input. A
TAPBRANCH destination needs room for the second result register. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions ExtensionOp.TxGet

private theorem txFrame (b : UInt8) :
    Opcode.txGet.frame k (b::bs) =
      if (b % 16).toNat ≠ 15 then Wire.fixed (indexFlag (b % 16).toNat+1) (b::bs)
      else some .success := by
  have shape := txShape (b % 16)
  have bound : (b % 16).toNat < 16 := by simp [UInt8.toNat_mod]; omega
  simp only [Opcode.frame, List.head?_cons, bind, Option.bind]
  cases q : query (b % 16) with
  | none =>
    rw [q] at shape
    rw [if_neg (by omega)]
  | some request =>
    rw [q] at shape
    cases request with
    | direct f =>
      change indexFlag (b % 16).toNat = 0 ∧ (b % 16).toNat ≤ 14 at shape
      rw [if_pos (by omega), shape.1]
    | indexed f =>
      change indexFlag (b % 16).toNat = 1 ∧ (b % 16).toNat ≤ 14 at shape
      rw [if_pos (by omega), shape.1]

theorem txFieldMask (kind : UInt8) : rv.mask kind.toNat 15 = (kind % 16).toNat :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
     rv.mask b.toNat 15 = (b % 16).toNat by decide +kernel) kind.toFin

theorem Shared.tx (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+46) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (tag : w 12 = kind.toNat) (_field : hi kind = 4) :
    OperandStep text domain s v pc p len m (Opcode.txGet.frame k (kind::bs)) := by
  let b := kind % 16
  let z := put (put w 20 b.toNat) 10 (rv.plus 0 15)
  have step := code.txField rv w
  dsimp only at step
  rw [tag,txFieldMask] at step
  change runSegment _ _ _ _ _ = if b.toNat ≠ 15 then .tail (address (ext+77)) z
    else .tail (address (ext+49)) z at step
  have scan : Scan domain v u z pc p len start a m bs :=
    ⟨(h.toLive.write 20 _ (by decide)).write 10 _ (by decide),h.reader,h.scan⟩
  rw [txFrame]
  by_cases known : b.toNat ≠ 15
  · rw [if_pos known] at step ⊢
    obtain ⟨delta,flag,mode⟩ := code.txIndex rv z b rfl (indexFlag_eq b)
    rw [if_neg scan.scan] at mode
    have size := (hit.then_tail r.exit_.image (by decide) step).then_tail r.exit_.image (by decide) mode
    have done := size.then_tail r.exit_.image (by decide) (code.txSize rv _)
    have kept := (scan.write 10 delta rfl).write 11 (rv.ltU delta 7) rfl
    exact prepend _ (r.skip done kept flag)
  rw [if_neg known] at step ⊢
  have done := (hit.then_tail r.exit_.image (by decide) step).then_tail r.exit_.image
    (by decide) (code.success rv z)
  exact ⟨_, scan.away, (scan.write 10 _ rfl).toLive.finish r.common.layout r.exit_ done⟩

theorem Shared.tap (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+131) w a)
    (h : Scan domain v u w pc p len start a m bs) (dst : w 9 = k) :
    OperandStep text domain s v pc p len m (Opcode.tapBranch.frame k (0x32::bs)) := by
  have test := code.tap rv w
  dsimp only at test
  rw [dst, show put w 10 (rv.plus 0 14) 10 = 14 from rfl] at test
  let z := put w 10 (rv.plus 0 14)
  have scan := h.write 10 (rv.plus 0 14) rfl
  rw [Opcode.frame]
  split
  · rename_i small
    rw [if_neg (by omega)] at test
    have mode := code.tapMode z
    rw [if_neg scan.scan] at mode
    have next := hit.then_tail r.exit_.image (by decide) test
    have size := next.then_tail r.exit_.image (by decide) mode
    have done := size.then_tail r.exit_.image (by decide) (code.tapSize rv z)
    exact prepend _ (r.skip done (scan.write 11 _ rfl) rfl)
  rw [if_pos (by omega)] at test
  exact r.reject (hit.then_tail r.exit_.image (by decide) test) scan.toLive

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
