import ExecBankCursorCallCode
import VerifierOperandWord

/-! Parse both checked ULEB32 fields at arbitrary program and reader
  positions, retaining the suffix and all non-operand caller bytes. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word cursor pc fuel p len id op pool selector n : Nat}
  {bs tail rest : Bytes}

structure Pending (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (id op pool : Nat) : Prop extends BankOp.Frame domain v w pc m where
  deques : w 8 = pool
  bank : w 9 = id
  index : w 19 = op
  dst : w 20 = v 13
  machine : w 21 = v 10

theorem Pending.keep (frame : Pending domain v w pc m id op pool)
    (regs : Preserved w t) (same : ∀ i, BankOp.base v+40 ≤ i → i < v 2 → a i = m i) :
    Pending domain v t pc a id op pool :=
  ⟨frame.toFrame.keep regs same, (regs 8 rfl).trans frame.deques, (regs 9 rfl).trans frame.bank,
    (regs 19 rfl).trans frame.index, (regs 20 rfl).trans frame.dst, (regs 21 rfl).trans frame.machine⟩

private theorem CallCode.readSelector
    (code : CallCode (loadLinked text 0) start word cursor)
    (leaf : Link.Leaf text word ulebBytes) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+235) w m)
    (active : Active domain v w pc m id op pool)
    (mapped : Mapped domain 24 (v 11)) (program : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (above : v 2 ≤ v 11) (wire : p+len ≤ BankOp.base v ∨ v 2 ≤ p)
    (first : ReleaseBatch.u32 bs = some (selector, tail)) :
    ∃ t a k, Pending domain v t pc a id op pool ∧ t 18 = v 11 ∧
      readLE a 4 (BankOp.base v+16) = selector ∧ OperandReader (v 11) p len a tail ∧
      (∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) →
        (i < BankOp.base v+16 ∨ BankOp.base v+20 ≤ i) → a i = m i) ∧
      Link.AtPC text domain s k (start+243) t a := by
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (selectorArgs rv w) 1 (address (start+242))
  have invoke : Link.AtPC text domain s (fuel+7) word r m :=
    (hit.then_tail image (by decide) (code.selector rv w)).then_tail
      image (by decide) (Replay.direct_call code.first _)
  have reader : r 10 = v 11 := by
    change rv.plus (w 11) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have saved : r 18 = v 11 := by
    change rv.plus (r 10) 0 = _
    rw [reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dest : r 11 = BankOp.base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have frame : Pending domain v r pc m id op pool := by
    refine ⟨?_, active.deques, active.bank, active.index, ?_, ?_⟩
    · unfold r selectorArgs
      dsimp only
      iterate 6 refine BankOp.Frame.put ?_ _ _ (by decide)
      exact active.toFrame
    · change rv.plus (w 13) 0 = _
      rw [active.dst]
      exact Nat.mod_eq_of_lt (active.stack.fits 13)
    change rv.plus (w 10) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  obtain ⟨t, a, held, answer, back, _, same, decoded⟩ :=
    operand_word leaf invoke (pc := start+242) rfl reader dest mapped program input
      (by omega) (by omega) (by omega)
  have parse := (Batch.word_source bs).trans first
  obtain ⟨after, stored⟩ := decoded _ _ parse
  have ok := code.haveSelector t
  rw [if_neg (show t 10 ≠ 0 by simp [answer,parse])] at ok
  exact ⟨t, a, _, frame.keep held (fun i lo hi => same i (by omega) (.inr (by omega))),
    (held 18 rfl).trans saved, stored, after, fun i h out => same i h (.inr out),
    back.then_tail image (by decide) ok⟩

theorem CallCode.words
    (code : CallCode (loadLinked text 0) start word cursor)
    (leaf : Link.Leaf text word ulebBytes) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+235) w m)
    (active : Active domain v w pc m id op pool)
    (mapped : Mapped domain 24 (v 11)) (program : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (above : v 2 ≤ v 11) (wire : p+len ≤ BankOp.base v ∨ v 2 ≤ p)
    (first : ReleaseBatch.u32 bs = some (selector, tail))
    (second : ReleaseBatch.u32 tail = some (n, rest)) :
    ∃ t a k, Pending domain v t pc a id op pool ∧
      readLE a 4 (BankOp.base v+16) = selector ∧ readLE a 4 (BankOp.base v+36) = n ∧
      OperandReader (v 11) p len a rest ∧
      (∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) →
        (i < BankOp.base v+16 ∨ BankOp.base v+40 ≤ i) → a i = m i) ∧
      Link.AtPC text domain s k (start+248) t a := by
  obtain ⟨u, a, k, frame, ptr, sel, after, saved, step⟩ :=
    code.readSelector leaf image hit active mapped program input above wire first
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (stepArgs rv u) 1 (address (start+247))
  have invoke : Link.AtPC text domain s (k+4) word r a :=
    (step.then_tail image (by decide) (code.step rv u)).then_tail
      image (by decide) (Replay.direct_call code.second _)
  have reader : r 10 = v 11 := by
    change rv.plus (u 18) 0 = _
    rw [ptr]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dest : r 11 = BankOp.base v+36 := by
    change rv.plus (u 2) 36 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have armed : Pending domain v r pc a id op pool := by
    refine ⟨?_, frame.deques, frame.bank, frame.index, frame.dst, frame.machine⟩
    unfold r stepArgs
    iterate 3 refine BankOp.Frame.put ?_ _ _ (by decide)
    exact frame.toFrame
  obtain ⟨t, z, held, answer, back, _, same, decoded⟩ :=
    operand_word leaf invoke (pc := start+247) rfl reader dest mapped program after
      (by omega) (by omega) (by omega)
  have parse := (Batch.word_source tail).trans second
  obtain ⟨remaining, stored⟩ := decoded _ _ parse
  have ok := code.haveStep t
  rw [if_neg (show t 10 ≠ 0 by simp [answer,parse])] at ok
  exact ⟨t, z, _, armed.keep held (fun i lo hi => same i (by omega) (.inr (by omega))),
    (read_same _ _ (fun i lo hi => same i (by omega) (.inr (by omega)))).trans sel, stored, remaining,
    fun i away out => (same i away (.inr (by omega))).trans (saved i away (by omega)),
    back.then_tail image (by decide) ok⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
