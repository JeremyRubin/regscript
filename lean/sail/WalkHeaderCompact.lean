import WalkHeaderCounts

/-! Check the count form selection and both compact stores. The
  low three bits specify banks and the next three specify routines. -/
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

private theorem choiceFacts (op : Alu) (w : Registers) :
    let t := countChoice op w
    FieldSaved w t ∧ t 10 = op.plus 0 62 ∧ t 18 = op.mask (w 10) 127 :=
  ⟨((FieldSaved.refl w).write 18 _ (by decide)).write 10 _ (by decide), rfl, rfl⟩

theorem HeaderCountCode.choose (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site-303) w m) (tag : w 10 = b.val) :
    ∃ t, Link.AtPC text domain s (fuel+3)
        (if b.val%128 < 63 then site-300 else site-189) t m ∧
      FieldSaved w t ∧ t 18 = b.val%128 := by
  obtain ⟨same, limit, value⟩ := choiceFacts rv w
  rw [tag, show rv.mask b.val 127 = b.val%128 from Nat.and_two_pow_sub_one_eq_mod _ 7] at value
  refine ⟨_, ?_, same, value⟩
  apply hit.then_tail image (by decide)
  rw [code.select]
  dsimp only
  rw [limit, value, show rv.plus 0 62 = 62 by decide]
  split <;> split <;> first | rfl | omega

private theorem compactFacts (op : Alu) (w : Registers) :
    let t := compactCounts op w
    FieldSaved w t ∧ t 10 = op.mask (w 18) 7 ∧ t 18 = op.right (w 18) 3 :=
  ⟨((FieldSaved.refl w).write 10 _ (by decide)).write 18 _ (by decide), rfl, rfl⟩

theorem HeaderCountCode.short (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-300) w m) (tag : w 18 = h) (small : h < 63)
    (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1)) (input : FieldReader v m origin len xs) :
    HeaderRead text domain s v w m site origin len (Compute.readCounts h amount xs) := by
  obtain ⟨same, banks, routines⟩ := compactFacts rv w
  rw [tag, show rv.mask h 7 = h%8 from Nat.and_two_pow_sub_one_eq_mod _ 3] at banks
  rw [tag, show rv.right h 3 = h/8 from Nat.shiftRight_eq_div_pow _ 3] at routines
  unfold Compute.readCounts
  rw [if_pos small]
  refine HeaderRead.done (fuel := fuel+4) ?_ same banks routines (by omega) (by omega)
    stored bounds input
  have := bounds.room
  apply hit.then_segment image (by decide)
  rw [code.compact]
  dsimp only
  rw [args.sp, banks, routines, show rv.plus (v 2) 24 = v 2+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 28 = v 2+28 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store (Nat.mod_eq_of_lt (by omega : h%8 < 2^32))
    (Link.Reaches.store (Nat.mod_eq_of_lt (by omega : h/8 < 2^32)) (Link.Reaches.tail _ _ _ _))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
