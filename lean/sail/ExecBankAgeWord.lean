import ExecBankAgeWordCode
import ExecBankAgeStore
import VerifierOperandWord

/-! Read the full ULEB32 age and spill its zero-extended value. -/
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
    (branch : AgeBranch (loadLinked text 0) start)
    (leaf : Link.Leaf text word ulebBytes)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+317) w m)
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
  let r := put (wordArgs rv w) 1 (address (start+323))
  have invoke : Link.AtPC text domain s (fuel+6) word r m :=
    (hit.then_tail image (by decide) (code.prepare rv w)).then_tail
      image (by decide) (Replay.direct_call code.call _)
  have reader : r 10 = v 11 := by
    change rv.plus (w 11) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dest : r 11 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have saved : r 18 = v 13 := by
    change rv.plus (w 13) 0 = _
    rw [active.dst]
    exact Nat.mod_eq_of_lt (active.stack.fits 13)
  have machine : r 20 = v 10 := by
    change rv.plus (w 10) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have frame : Frame domain v r pc m := by
    unfold r wordArgs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, a, held, answer, back, _, same, decoded⟩ :=
    operand_word leaf invoke (pc := start+323) rfl reader dest mapped program input
      (by omega) (by omega) (by omega)
  have parse := (Batch.word_source bs).trans read
  obtain ⟨after, stored⟩ := decoded _ _ parse
  have ok := code.status t
  rw [if_neg (show t 10 ≠ 0 by simp [answer,parse])] at ok
  have next := back.then_tail image (by decide) ok
  have current : Frame domain v t pc a :=
    frame.keep held (fun i lo hi => same i (by omega) (.inr (by omega)))
  let z := storeLE a 8 (base v+8) value
  have step : Link.AtPC text domain s (fuel+6+54+1+4) (start+328) (resume rv (put t 10 value)) z := by
    apply next.then_segment image (by decide)
    rw [code.finish, current.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => current.stack.mapped i (by omega) (by omega)) stored ?_
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have limit : value < 2^32 := stored ▸ read_fits a 4 _
  have data : Aged domain v (resume rv (put t 10 value)) pc z id op pool value := by
    refine ⟨?_, ?_, ?_, (held 9 rfl).trans active.bank, (held 19 rfl).trans active.index,
      (held 8 rfl).trans active.deques, read_store _ _ _ _ (by omega)⟩
    · unfold resume
      iterate 3 refine Frame.put ?_ _ _ (by decide)
      exact current.keep (fun _ _ => rfl) (fun i lo hi => store_outside _ _ _ _ i (by omega))
    · change rv.plus (t 20) 0 = _
      rw [held 20 rfl, machine]
      exact Nat.mod_eq_of_lt (active.stack.fits 10)
    change rv.plus (t 18) 0 = _
    rw [held 18 rfl, saved]
    exact Nat.mod_eq_of_lt (active.stack.fits 13)
  have out := data.branch branch image step
  rw [show (if op = 0 then start+36 else start+329) =
      start+(if op = 0 then 36 else 329) by split <;> rfl] at out
  exact ⟨a, after, fun i rd h => same i rd (.inr (by omega)),
    _, _, z, fun i h => store_outside _ _ _ _ _ (by omega), data, out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
