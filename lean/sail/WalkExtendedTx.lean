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
    Opcode.txGet.frame k (0x30::b::bs) =
      if 14 ≥ b.toNat then Wire.fixed (indexFlag b.toNat+1+1) (0x30::b::bs)
      else some .success := by
  have shape := txShape b
  simp only [Opcode.frame, List.getElem?_cons_succ, List.getElem?_cons_zero,
    bind, Option.bind]
  cases q : query b with
  | none =>
    rw [q] at shape
    rw [if_neg (Nat.not_le.mpr shape)]
  | some request =>
    rw [q] at shape
    cases request with
    | direct f =>
      change indexFlag b.toNat = 0 ∧ b.toNat ≤ 14 at shape
      rw [if_pos shape.2, shape.1]
    | indexed f =>
      change indexFlag b.toNat = 1 ∧ b.toNat ≤ 14 at shape
      rw [if_pos shape.2, shape.1]

theorem Shared.tx (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+154) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (Opcode.txGet.frame k (0x30::bs)) := by
  have read := r.read code.tx (.inr rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons b bs =>
    obtain ⟨n, t, c, live, field, _, back⟩ := read
    let z := put (put t 13 b.toNat) 10 (rv.plus 0 14)
    have next : Link.AtPC text domain s (n+3) (if 14 ≥ b.toNat then ext+400 else ext+162) z c := by
      apply back.then_segment r.exit_.image (by decide)
      rw [code.txField, live.addr (pos := 1240) (by decide)]
      refine Link.Reaches.load (live.local (by decide)) field ?_
      dsimp only
      rw [show put (put t 13 b.toNat) 10 (rv.plus 0 14) 10 = 14 from rfl]
      split <;> exact Link.Reaches.tail _ _ _ _
    have scan : Scan domain v u z pc p len start c m bs :=
      (live.write 13 _ rfl).write 10 _ rfl
    rw [txFrame]
    by_cases known : 14 ≥ b.toNat
    · rw [if_pos known] at next ⊢
      obtain ⟨delta,flag,mode⟩ := code.txIndex rv z b rfl (indexFlag_eq b)
      rw [if_neg scan.scan] at mode
      let shifted := put z 10 delta
      have size : Link.AtPC text domain s (n+3+2) (ext+402) shifted c :=
        next.then_tail r.exit_.image (by decide) mode
      have done := size.then_tail r.exit_.image (by decide) (code.txSize rv shifted)
      have kept := (scan.write 10 delta rfl).write 11 (rv.ltU delta 7) rfl
      exact prepend _ (prepend _ (r.skip done kept flag))
    rw [if_neg known] at next ⊢
    have done := next.then_tail r.exit_.image (by decide) (code.success rv z)
    exact ⟨_, scan.away, (scan.write 10 _ rfl).toLive.finish r.common.layout r.exit_ done⟩

theorem Shared.tap (r : Shared text start ext byte take)
    (code : Simple (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+60) w a)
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
