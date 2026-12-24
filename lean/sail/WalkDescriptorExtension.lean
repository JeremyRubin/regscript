import WalkDescriptorPrefix

/-! The extension byte must be at least 15. Its low nibble replaces
  the arity and the high nibble selects the return mask format. -/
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

private theorem loadedFacts (op : Alu) (first : Bool) (w : Registers) (n : Nat) :
    let t := extLoaded op first w n
    Restores w t ∧ t (extReg first) = n ∧
      t (limitReg first) = (if first then op.plus 0 15 else w 22) := by
  cases first <;> refine ⟨?_, rfl, rfl⟩
  all_goals
    intro k ne quiet
    have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
    simp only [extLoaded, extBase, Bool.false_eq_true, ↓reduceIte, put, free]

theorem ExtensionCode.loadArity (code : ExtensionCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (FieldPart.extension.resume site first) w m)
    (loaded : readLE m 1 (v 2+18392) = n) :
    ∃ steps t, Link.AtPC text domain s steps (if n < 15 then site+135 else extReady site first) t m ∧
      Restores w t ∧ t (extReg first) = n ∧ t (limitReg first) = 15 := by
  obtain ⟨same, nEq, limit⟩ := loadedFacts rv first w n
  have exactLimit : (if first then rv.plus 0 15 else w 22) = 15 := by
    split
    · decide
    exact (p.later (by simp_all)).2.1
  have := bounds.room
  have slot (op : Alu) : extBase op w 10 = op.plus (w 2) (op.plus 16384 2008) := rfl
  have ptr : rv.plus (extBase rv w 10) 0 = v 2+18392 := by
    rw [slot, p.sp, show rv.plus 16384 2008 = 18392 by decide,
      show rv.plus (v 2) 18392 = v 2+18392 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fuel+(if first then 6 else 5), _, ?_, same, nEq, limit.trans exactLimit⟩
  apply hit.then_segment image (by cases first <;> decide)
  rw [code.load, ptr]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  dsimp only
  rw [limit, exactLimit]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem arityFacts (op : Alu) (first : Bool) (w : Registers) :
    Restores w (extRegs op first w) ∧
      extRegs op first w (extReg first) = extCount op first w := by
  cases first <;> refine ⟨?_, rfl⟩
  all_goals
    intro k ne quiet
    have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
    simp only [extRegs, extReg, Bool.false_eq_true, ↓reduceIte, put, free]

theorem ExtensionCode.decodeArity (code : ExtensionCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (extReady site first) w m)
    (ext : w (extReg first) = n) (limit : w (limitReg first) = 15) :
    ∃ t, Link.AtPC text domain s (fuel+4)
        (if n/16 ≠ 15 then prefixPC site first else FieldPart.low.entry site first) t
        (storeLE m 1 (row v i+26) (n%16)) ∧
      Restores w t ∧ t (extReg first) = n/16 := by
  obtain ⟨same, count⟩ := arityFacts rv first w
  have hi : extCount rv first w = n/16 := by rw [extCount, ext, tagShift]
  have lo : rv.byte (extArity rv first w) = n%16 := by
    rw [extArity, ext, tagMask]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ?_, same, count.trans hi⟩
  apply hit.then_segment image (by decide)
  rw [code.arity]
  dsimp only
  rw [(p.slots bounds).2.2, lo, hi, limit]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
