import WalkHeaderWide

/-! A long encoding of two small counts is canonical only for seven
  banks and seven routines, which has no compact code. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}
variable {piece : LayoutRead} {amount : Option Nat} {h : Nat}
variable {portion : Option (Option Nat × ReleaseDirectory.Wire)}
variable {parsedHeader : Option (Compute.Header × ReleaseDirectory.Wire)}

abbrev wideOK (regions routines : Nat) :=
  regions ≥ 8 ∨ routines ≥ 8 ∨ (regions = 7 ∧ routines = 7)

def WideEnd (text : List Nat) (domain : Nat → Prop) (s : Cpu) (w : Registers)
    (m : RAM) (site regions routines : Nat) :=
  ∃ steps t, Link.AtPC text domain s steps
      (if wideOK regions routines then site-296 else site+135) t m ∧
    FieldSaved w t ∧ (wideOK regions routines → t 10 = regions ∧ t 18 = routines)

theorem HeaderCountCode.takeWide (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site-145) w m)
    (regions : w 10 = n) (routines : w 11 = b.val) (ok : wideOK n b.val) :
    WideEnd text domain s w m site n b.val := by
  have step := hit.then_tail image (by decide) (code.accept rv w)
  have value : rv.plus (w 11) 0 = b.val := by
    rw [routines]; exact Nat.mod_eq_of_lt (by omega)
  unfold WideEnd
  rw [if_pos ok]
  exact ⟨_, _, step, (FieldSaved.refl w).write 18 _ (by decide), fun _ => ⟨regions, value⟩⟩

private theorem sevenFacts (op : Alu) (w : Registers) :
    let t := sevenPair op (put w 18 (op.plus 0 7))
    FieldSaved w t ∧ t 10 = op.plus 0 7 ∧ t 18 = op.plus 0 7 ∧ t 12 = op.plus 0 7 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold sevenPair
  iterate 3 refine FieldSaved.write ?_ _ _ (by decide)
  exact FieldSaved.refl _

theorem HeaderCountCode.smallPair (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site-170) w m)
    (regions : w 10 = n) (routines : w 11 = b.val) (small : n ≤ 7) (short : b.val ≤ 7) :
    WideEnd text domain s w m site n b.val := by
  have banks := code.banks rv w
  have test : put w 18 (rv.plus 0 7) 18 = 7 := rfl
  dsimp only at banks
  rw [regions, test] at banks
  unfold WideEnd
  by_cases seven : n = 7
  · rw [if_neg (fun ne => ne seven)] at banks
    have next := hit.then_tail image (by decide) banks
    have pair := code.pair rv (put w 18 (rv.plus 0 7))
    obtain ⟨same, firstReg, secondReg, lastReg⟩ := sevenFacts rv w
    have byte : put w 18 (rv.plus 0 7) 11 = b.val := routines
    dsimp only at pair
    rw [byte, lastReg, show rv.plus 0 7 = 7 by decide] at pair
    by_cases both : b.val = 7
    · rw [if_pos both] at pair
      rw [if_pos (show wideOK n b.val from .inr (.inr ⟨seven,both⟩))]
      exact ⟨_, _, next.then_tail image (by decide) pair, same,
        fun _ => ⟨firstReg.trans seven.symm, secondReg.trans both.symm⟩⟩
    have invalid : ¬ wideOK n b.val := by unfold wideOK; omega
    rw [if_neg invalid]
    rw [if_neg both] at pair
    have fail := next.then_tail image (by decide) pair
    exact ⟨_, _, fail.then_tail image (by decide) (code.fail _), same, fun h => (invalid h).elim⟩
  have invalid : ¬ wideOK n b.val := by unfold wideOK; omega
  rw [if_neg invalid]
  rw [if_pos seven] at banks
  exact ⟨_, _, hit.then_tail image (by decide) banks,
    (FieldSaved.refl w).write 18 _ (by decide), fun h => (invalid h).elim⟩


theorem HeaderCountCode.chooseWide (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if 7 < n then site-145 else site-171) w m)
    (regions : w 10 = n) (routines : w 11 = b.val) (limit : w 12 = 7) :
    WideEnd text domain s w m site n b.val := by
  split at hit
  · rename_i large
    exact code.takeWide image hit regions routines (.inl large)
  have test := code.routines w
  rw [limit, routines] at test
  split at test
  · rename_i large
    exact code.takeWide image (hit.then_tail image (by decide) test) regions routines
      (.inr (.inl large))
  exact code.smallPair image (hit.then_tail image (by decide) test) regions routines
    (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
