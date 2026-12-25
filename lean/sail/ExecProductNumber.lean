import ExecProductNumberFold
import ExecPolicyNumber

/-! Check the register and bank widths, then either return a
  literal zero or scan the source. The final addend reverses the
  width branches around the common failure epilogue. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier PolicyOp.Number

namespace NumberCode

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc product fuel p : Nat} {arg : Operand} {sel : UInt8} {xs : Bytes}

private theorem literal (code : NumberCode (loadLinked text 0) product arg) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+(arg.done-13)) t m)
    (live : Live domain v w t pc m arg) (span : Span domain v m p xs)
    (tag : t arg.tagReg = sel.toNat) (size : t arg.lenReg = xs.length) :
    Converted text domain s v w pc product m arg (number sel xs) := by
  let u := masked arg t
  have held : Live domain v w u pc m arg :=
    ((live.temp arg.ptrReg _ (by cases arg <;> rfl)).temp arg.tmpReg _
      (by cases arg <;> rfl)).set _
  have zero : u arg.reg = 0 := by cases arg <;> rfl
  have test := code.zero t
  dsimp only at test
  have mask : rv.mask (t arg.tagReg) 240 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48 := by
    rw [tag, (selector sel).2]
  unfold number
  split
  · rename_i zeros
    rw [if_pos (mask.mpr zeros)] at test
    exact held.result zero (hit.then_tail image (by decide) test)
  rename_i other
  rw [if_neg (mt mask.mp other)] at test
  have step := hit.then_tail image (by decide) test
  have edge := code.empty u
  have length : u arg.lenReg = xs.length := by cases arg <;> exact size
  by_cases empty : xs.length = 0
  · rw [if_pos (length.trans empty)] at edge
    rw [List.length_eq_zero_iff.mp empty]
    exact held.result zero (step.then_tail image (by decide) edge)
  rw [if_neg (mt (fun eq => length.symm.trans eq) empty)] at edge
  exact code.read image (step.then_tail image (by decide) edge) held span length empty

private theorem nonregister (code : NumberCode (loadLinked text 0) product arg)
    (layout : Layout (loadLinked text 0) product) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+arg.start+18) t m)
    (live : Live domain v w t pc m arg) (span : Span domain v m p xs)
    (tag : t arg.tagReg = sel.toNat) :
    if (64 ≤ sel.toNat ∧ sel.toNat < 128) ∧ xs.length ≠ 8 then PolicyOp.Answer text domain s v pc m false
    else Converted text domain s v w pc product m arg (number sel xs) := by
  let u := loaded arg rv t xs.length
  have held : Live domain v w u pc m arg :=
    (((live.temp 12 _ rfl).temp arg.lenReg _ (by cases arg <;> rfl)).temp 12 _ rfl).temp 13 _ rfl
  have sign : rv.signedKey (u 12) < rv.signedKey (u 13) ↔
      ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128) := by
    change rv.signedKey (srai (rv.left (t arg.tagReg) 56) 56) < rv.signedKey 64 ↔ _
    rw [tag, (selector sel).1]
  have step : Link.AtPC text domain s (fuel+5)
      (if 64 ≤ sel.toNat ∧ sel.toNat < 128 then product+arg.start+23 else product+(arg.done-13))
      u m := by
    have := live.stack.top
    have := live.stack.fits 2
    apply hit.then_segment image (by decide)
    rw [code.bank, live.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.size ?_
    dsimp only
    by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
    · rw [if_neg (fun h => sign.mp h bank), if_pos bank]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (sign.mpr bank), if_neg bank]
    exact Link.Reaches.tail _ _ _ _
  have length : u arg.lenReg = xs.length := by cases arg <;> rfl
  by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
  · rw [if_pos bank] at step
    have check := code.check u
    dsimp only at check
    rw [length] at check
    have saved := held.temp 12 8 rfl
    by_cases bad : xs.length ≠ 8
    · simp only [bad, ne_eq, not_false_eq_true, ↓reduceIte, ite_self] at check
      rw [if_pos ⟨bank, bad⟩]
      exact saved.toFrame.abort layout image (step.then_tail image (by decide) check)
    simp only [show xs.length = 8 by omega, ↓reduceIte, ne_eq, not_true_eq_false, ite_self] at check
    rw [if_neg (fun h => bad h.2)]
    exact code.literal image (step.then_tail image (by decide) check) saved span
      (by cases arg <;> exact tag) (by cases arg <;> exact length)
  rw [if_neg bank] at step
  rw [if_neg (fun h => bank h.1)]
  exact code.literal image step held span (by cases arg <;> exact tag) length

private theorem register (code : NumberCode (loadLinked text 0) product arg)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (product+arg.start+14) t m)
    (live : Live domain v w t pc m arg) (span : Span domain v m p xs) :
    ∃ n, Link.AtPC text domain s n (if xs.length ≠ 8 then product+199 else product+(arg.done-8))
      (sized arg t xs.length) m := by
  have := live.stack.top
  have := live.stack.fits 2
  have check : Link.AtPC text domain s (fuel+3)
      (if arg = .add2 then
         if xs.length ≠ 8 then product+199 else product+arg.start+17
       else if xs.length = 8 then product+(arg.done-8) else product+arg.start+17)
      (sized arg t xs.length) m := by
    apply hit.then_segment image (by decide)
    rw [code.width, live.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> split <;> exact Link.Reaches.tail _ _ _ _
  have jump := code.direct (sized arg t xs.length)
  by_cases last : arg = .add2
  · rw [if_pos last] at check jump
    split
    · rename_i bad
      rw [if_pos bad] at check
      exact ⟨_, check⟩
    rename_i ok
    rw [if_neg ok] at check
    exact ⟨_, check.then_tail image (by decide) jump⟩
  rw [if_neg last] at check jump
  split
  · rename_i bad
    rw [if_neg bad] at check
    exact ⟨_, check.then_tail image (by decide) jump⟩
  rename_i ok
  rw [if_pos (by omega)] at check
  exact ⟨_, check⟩

theorem run (code : NumberCode (loadLinked text 0) product arg)
    (layout : Layout (loadLinked text 0) product) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+arg.start+11) w m)
    (active : Context domain v w pc m) (tag : readLE m 1 (base v+39) = sel.toNat)
    (span : Span domain v m p xs) :
    match ReleaseWords.numeric sel xs with
    | none => PolicyOp.Answer text domain s v pc m false
    | some x => ∃ n t, Context domain v t pc m ∧ (arg.reg ≠ 19 → t 19 = w 19) ∧
        t 20 = w 20 ∧ (arg.reg ≠ 21 → t 21 = w 21) ∧ t arg.reg = x.toNat ∧
        Link.AtPC text domain s n (product+arg.done) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := tagged arg w sel.toNat
  have live : Live domain v w t pc m arg :=
    ((Live.init arg active).temp arg.tagReg _ (by cases arg <;> rfl)).temp arg.lenReg _
      (by cases arg <;> rfl)
  have step : Link.AtPC text domain s (fuel+3)
      (if sel.toNat ≥ 15 then product+arg.start+18 else product+arg.start+14) t m := by
    apply hit.then_segment image (by decide)
    rw [code.tag, active.sp, show rv.plus (base v) 39 = base v+39 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) tag ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [numeric]
  by_cases large : sel.toNat ≥ 15
  · rw [if_pos large] at step
    have result := code.nonregister (sel := sel) layout image step live span (by cases arg <;> rfl)
    simp only [Nat.not_lt.mpr large, false_or]
    by_cases fail : (64 ≤ sel.toNat ∧ sel.toNat < 128) ∧ xs.length ≠ 8
    · rw [if_pos fail] at result ⊢
      exact result
    rw [if_neg fail] at result ⊢
    exact result
  rw [if_neg large] at step
  let u := sized arg t xs.length
  have saved : Live domain v w u pc m arg :=
    (live.temp arg.tagReg _ (by cases arg <;> rfl)).temp arg.lenReg _ (by cases arg <;> rfl)
  obtain ⟨_, check⟩ := code.register image step live span
  by_cases bad : xs.length ≠ 8
  · rw [if_pos bad] at check
    rw [if_pos ⟨Or.inl (by omega), bad⟩]
    exact saved.toFrame.abort layout image check
  rw [if_neg bad] at check
  rw [if_neg (fun h => bad h.2)]
  have size : u arg.lenReg = xs.length := by
    rw [show xs.length = 8 by omega]
    cases arg <;> rfl
  have plain : number sel xs = (VM.unsigned xs).toUInt64 := if_neg (by omega)
  rw [plain]
  exact code.read image check saved span size (by omega)

end NumberCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
