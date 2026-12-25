import WalkDescriptorStores

/-! Run the loaded word through the peeled size check and both tag
  paths. A rejected first alias has no descriptor stores. -/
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

def tagDest (site : Nat) (first : Bool) (n : Nat) :=
  if first = true ∧ n/16 = 0 then site+135 else tagPC site first (n%16)

def tagRAM (v : Registers) (m : RAM) (i : Nat) (first : Bool) (n : Nat) :=
  if first = true ∧ n/16 = 0 then m else writeTag v m i n

private theorem introRegs (op : Alu) (w : Registers) (n : Nat) :
    let t := firstTag op w n
    Restores w t ∧ t 10 = op.right n 4 ∧ t 11 = n ∧ Restores w (firstStore op t) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  all_goals
    intro k ne quiet
    have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
    simp only [firstStore, firstTag, put, free, ↓reduceIte]

private theorem nextRegs (op : Alu) (w : Registers) (n : Nat) :
    Restores w (nextStore op w n) := by
  intro k ne quiet
  have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [nextStore, put, free, ↓reduceIte]

theorem TagCode.leading (code : TagCode (loadLinked text 0) site) (image : Link.Image text)
    (bounds : FieldBounds domain v origin len) (p : Position v w true i)
    (hit : Link.AtPC text domain s fuel (site-131) w m)
    (loaded : readLE m 4 (v 2+10560) = n) :
    Link.AtPC text domain s (fuel+3) (if n/16 = 0 then site+135 else site-128)
      (firstTag rv w n) m := by
  apply hit.then_segment image (by decide)
  rw [code.guardSize, p.wordAddress bounds]
  refine Link.Reaches.load bounds.wordMapped loaded ?_
  dsimp only
  rw [(introRegs rv w n).2.1, tagShift]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem TagCode.run (code : TagCode (loadLinked text 0) site) (image : Link.Image text)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (FieldPart.header.resume site first) w m)
    (loaded : readLE m 4 (v 2+10560) = n) :
    ∃ steps t, Link.AtPC text domain s steps (tagDest site first n) t
      (tagRAM v m i first n) ∧ Restores w t := by
  cases first
  · refine ⟨fuel+7, _, ?_, nextRegs rv w n⟩
    apply hit.then_segment image (by decide)
    rw [show FieldPart.header.resume site false = site+84 from rfl, code.laterRow,
      p.wordAddress bounds]
    refine Link.Reaches.load bounds.wordMapped loaded ?_
    rw [tagShift, tagMask, (p.later rfl).2.1]
    exact tagStores.run p bounds n
  have start := code.leading image bounds p hit loaded
  obtain ⟨same, sizeEq, wordEq, done⟩ := introRegs rv w n
  by_cases empty : n/16 = 0
  · rw [if_pos empty] at start
    rw [tagDest, tagRAM, if_pos ⟨rfl, empty⟩, if_pos ⟨rfl, empty⟩]
    exact ⟨_, _, start, same⟩
  rw [if_neg empty] at start
  simp only [tagDest, tagRAM, empty, and_false, ↓reduceIte]
  refine ⟨fuel+3+6, _, ?_, done⟩
  apply start.then_segment image (by decide)
  rw [code.firstRow, sizeEq, wordEq, tagShift, tagMask]
  exact tagStores.run (p.after same) bounds n

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
