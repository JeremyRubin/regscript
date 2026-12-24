import InputPrefixGate
import InputPrefixRejectSizes

/-! The valid argument checks do not need any size assumption on either
  witness descriptor. Execute those checks, then use the first failing
  limit to return before allocating the verify_input frame. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

private theorem countPass (w : Registers) (count : w 13 = 3 ∨ w 13 = 4) :
    ¬ countRegs rv w 5 < countRegs rv w 6 := by
  have cmp (op : Alu) :
      (countRegs op w 5 < countRegs op w 6) = (op.plus (w 13) (2^64-5) < op.plus 0 (2^64-2)) := rfl
  rw [cmp]
  rcases count with h | h <;> rw [h] <;> decide

theorem PrefixCode.rejectSizes (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr start)) (ram : Covers s m domain)
    (bounds : Verifier.Inputs r) (output : r 16 ≠ 0)
    (workspace : r 10 ≠ 0) (verifier : r 11 ≠ 0)
    (count : r 13 = 3 ∨ r 13 = 4) (items : r 12 ≠ 0)
    (slot : Mapped domain 8 (r 11+24))
    (auth : readLE (Verifier.initial m r) 8 (r 11+24) = callback) (nonnull : callback ≠ 0)
    (pool : r 15 ≠ 0) (word : r 14 < 2^64)
    (first : WitnessItem domain (Verifier.initial m r) (r 12) stream len)
    (program : WitnessItem domain (Verifier.initial m r) (r 12+16) wire bytes)
    (bad : ¬ (1 + itemSize len ≤ 4000000 ∧ bytes ≤ 4000000 ∧ r 14 ≤ 4000000)) :
    PrefixFailure text domain s start r (Verifier.initial m r) := by
  have init := code.initialize image ready ram bounds output workspace verifier
  have test := code.count rv (resetRegs r)
  dsimp only at test
  rw [if_neg (countPass (resetRegs r) count)] at test
  have more := init.then_tail image (by decide) test
  let t := countRegs rv (resetRegs r)
  have check := code.items rv t
  rw [if_neg (show t 12 ≠ 0 from items)] at check
  have next := more.then_tail image (by decide) check
  have loaded : Link.AtPC text domain s 17 (start+17) (gateRegs r callback) (Verifier.initial m r) := by
    apply next.then_segment image (k := 2) (by decide)
    have src : rv.plus (t 11) 24 = r 11+24 := by
      change rv.plus (r 11) 24 = _
      have := bounds.verifier
      exact Nat.mod_eq_of_lt (by omega)
    rw [code.callback, src]
    refine Link.Reaches.load slot auth ?_
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  apply (code.badSizes image loaded pool word first program bad).before
  intro i quiet
  have temp : i ≠ 17 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 28 := by simp [volatile] at quiet; omega
  simp only [gateRegs, countRegs, resetRegs, put, temp, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
