import ExecBankAgeWordCode
import ExecBankAgeStore
import VerifierOperandWord
import ExecPolicySizeTail

/-! Read the full ULEB32 age and resume with its zero-extended value in s1. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}

theorem WordCode.run
    (code : WordCode (loadLinked text 0) start word)
    (leaf : Link.Leaf text word ulebBytes)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+400) w m)
    (active : Active domain v w pc m id op pool)
    (mapped : Mapped domain 24 (v 11)) (program : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (above : v 2 ≤ v 11) (wire : p+len ≤ base v ∨ v 2 ≤ p)
    (read : ReleaseBatch.u32 bs = some (value, rest)) :
    ∃ a, OperandReader (v 11) p len a rest ∧
      (∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) → (i < base v ∨ v 2 ≤ i) → a i = m i) ∧
      Ready text domain s v pc start id op pool value a := by
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (wordArgs rv w) 1 (address (start+407))
  have invoke : Link.AtPC text domain s (fuel+7) word r m :=
    (hit.then_tail image (by decide) (code.prepare rv w)).then_tail
      image (by decide) (Replay.direct_call code.call _)
  have reader : r 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dest : r 11 = base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have saved : r 21 = v 13 := by
    change rv.plus (w 13) 0 = _
    rw [active.dst]
    exact Nat.mod_eq_of_lt (active.stack.fits 13)
  have machine : r 22 = v 10 := by
    change rv.plus (w 10) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have bank : r 20 = id := by
    have fits : ∀ i, w i < 2^64 := by
      apply PolicyOp.Size.AtWord.fits hit active.stack.fits
      intro i other
      exact active.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
    exact (Nat.mod_eq_of_lt (fits 11)).trans active.bank
  have frame : Frame domain v r pc m := by
    unfold r wordArgs
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, a, held, answer, back, _, same, decoded⟩ :=
    operand_word leaf invoke (pc := start+407) rfl reader dest mapped program input
      (by omega) (by omega) (by omega)
  have parse := (Batch.word_source bs).trans read
  obtain ⟨after, stored⟩ := decoded _ _ parse
  have ok := code.status t
  rw [if_neg (show t 10 ≠ 0 by simp [answer,parse])] at ok
  have next := back.then_tail image (by decide) ok
  have current : Frame domain v t pc a :=
    frame.keep held (fun i lo hi => same i (by omega) (.inr (by omega)))
  let u := resume rv (put t 9 value)
  have step : Link.AtPC text domain s (fuel+7+54+1+4) (start+412) u a := by
    apply next.then_segment image (by decide)
    rw [code.finish, current.sp,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.load (fun i lo hi => current.stack.mapped i (by omega) (by omega)) stored
    exact Link.Reaches.tail _ _ _ _
  have data : Live domain v u pc a id op pool := by
    refine ⟨?_, ?_, ?_, ?_, (held 19 rfl).trans active.index, (held 8 rfl).trans active.deques⟩
    · unfold u resume
      iterate 4 refine Frame.put ?_ _ _ (by decide)
      exact current
    · change rv.plus (t 22) 0 = _
      rw [held 22 rfl, machine]
      exact Nat.mod_eq_of_lt (active.stack.fits 10)
    · change rv.plus (t 21) 0 = _
      rw [held 21 rfl, saved]
      exact Nat.mod_eq_of_lt (active.stack.fits 13)
    change rv.plus (t 20) 0 = _
    rw [held 20 rfl]
    exact (Nat.mod_eq_of_lt (show r 20 < 2^64 from Nat.mod_lt _ (by decide))).trans bank
  exact ⟨a, after, fun i rd h => same i rd (.inr (by omega)),
    data.choose rfl code.branch (.inr code.back) image step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
