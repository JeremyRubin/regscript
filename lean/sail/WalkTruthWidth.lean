import WalkTruthValue

/-! The unsigned byte comparison after subtracting 64 selects
  precisely the registers and bank selectors for the width check.
  Compare all three resulting paths with release branchTruth. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}

def needsEight (sel : UInt8) := decide (sel.toNat < 15) || decide (sel.toNat ≥ 64)

private theorem widthTest (sel : UInt8) :
    206 < rv.mask (rv.plus sel.toNat (2^64-64)) 255 ↔ needsEight sel = false :=
  (show ∀ i : Fin 256, 206 < rv.mask (rv.plus i.val (2^64-64)) 255 ↔
    (decide (i.val < 15) || decide (i.val ≥ 64)) = false by decide +kernel) sel.toFin

theorem TruthCode.test (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+489) w m)
    (value : SourceOp.Borrow domain m p bs) (room : w 2+72 ≤ 2^64)
    (stack : Mapped domain 16 (w 2+56)) (ptr : readLE m 8 (w 2+56) = p)
    (size : readLE m 8 (w 2+64) = bs.length) (field : w 9 = sel.toNat) :
    Decision text domain s w m start (ReleaseControl.branchTruth sel bs) := by
  let t := widthRegs rv w bs.length
  have held : Preserved w t := by
    unfold t widthRegs
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ (by decide))
    exact .refl _
  have test : t 12 < t 10 ↔ needsEight sel = false := by
    have formula (op : Alu) : widthRegs op w bs.length 10 =
        op.mask (op.plus (w 9) (2^64-64)) 255 := rfl
    change 206 < widthRegs rv w bs.length 10 ↔ _
    rw [formula, field, widthTest]
  have step : Link.AtPC text domain s (fuel+5)
      (if needsEight sel = false then start+496 else start+494) t m := by
    apply hit.then_segment image (by decide)
    rw [code.width, show rv.plus (w 2) 64 = w 2+64 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => stack k (by omega) (by omega)) size ?_
    dsimp only
    by_cases skip : needsEight sel = false
    · rw [if_pos (test.mpr skip), if_pos skip]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt test.mp skip), if_neg skip]
    exact Link.Reaches.tail _ _ _ _
  unfold ReleaseControl.branchTruth
  cases required : needsEight sel with
  | false =>
    rw [required, if_pos rfl] at step
    simp only [needsEight] at required
    rw [required, if_neg (by simp), ← apply_ite some]
    exact (code.value image step value room stack ptr rfl field).before held
  | true =>
    rw [required, if_neg (by decide)] at step
    simp only [needsEight] at required
    rw [required]
    have check := code.eight t
    rw [show t 11 = bs.length from rfl] at check
    have kept := held.trans (.put_reg _ 10 8 (by decide))
    by_cases valid : bs.length = 8
    · rw [if_neg (fun ne => ne valid)] at check
      rw [if_neg (by simp [valid]), ← apply_ite some]
      exact (code.value image (step.then_tail image (by decide) check)
        value room stack ptr rfl field).before kept
    rw [if_pos valid] at check
    rw [if_pos (by simp [valid])]
    exact ⟨_, _, kept, step.then_tail image (by decide) check⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
