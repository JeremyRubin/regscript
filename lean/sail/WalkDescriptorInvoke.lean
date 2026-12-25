import WalkDescriptorCalls

/-! Execute any one of the eight descriptor reader sites, including its
  return-status branch. Only the two arguments and link are set up. -/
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

theorem FieldPart.place (p : FieldPart) : FieldSlot v (v 2+p.offset) p.width := by
  cases p <;> simp only [FieldSlot, offset, width, reduceCtorEq, ↓reduceIte] <;> omega

theorem FieldPart.args (p : FieldPart) (bounds : FieldBounds domain v origin len) (sp : w 2 = v 2) (link : Nat) :
    let t := put (p.setup rv w) 1 link
    Restores w t ∧ t 10 = programReader v ∧ t 11 = v 2+p.offset := by
  have := bounds.room
  have values (op : Alu) :
      let t := put (p.setup op w) 1 link
      t 10 = op.plus (w 2) (readerOffset op) ∧ t 11 = op.plus (w 2) (p.delta op) := by
    cases p <;> exact ⟨rfl, rfl⟩
  have deltaEq : p.delta rv = p.offset := by cases p <;> decide
  have bound : p.offset ≤ 18392 := by cases p <;> decide
  refine ⟨?_, (values rv).1.trans ?_, (values rv).2.trans ?_⟩
  · intro k ne quiet
    have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
    cases p <;> simp only [setup, put, ne, free, ↓reduceIte]
  · rw [sp, show readerOffset rv = 10064 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  rw [sp, deltaEq]
  exact Nat.mod_eq_of_lt (by omega)

theorem FieldPart.invoke (uleb : Link.Leaf text word ulebBytes) (octet : Link.Leaf text byte rsByteBytes)
    (bounds : FieldBounds domain v origin len) (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (part.target word byte) w m)
    (link : w 1 = address pc) (rd : w 10 = programReader v) (out : w 11 = v 2+part.offset) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧ Preserved w t ∧
      t 10 = (if (part.parse xs).isSome then 1 else 0) ∧
      FieldResult v m a origin len (v 2+part.offset) part.width (part.parse xs) := by
  have place := part.place (v := v)
  cases part
  · exact ⟨_, input.uleb uleb bounds hit link rd out place⟩
  all_goals exact ⟨_, input.octet octet bounds hit link rd out place⟩


theorem FieldCalls.read (code : FieldCalls (loadLinked text 0) site word byte)
    (image : Link.Image text) (uleb : Link.Leaf text word ulebBytes) (octet : Link.Leaf text byte rsByteBytes)
    (bounds : FieldBounds domain v origin len) (sp : w 2 = v 2)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (part.entry site first) w m) :
    ∃ steps t a, Link.AtPC text domain s steps
        (if (part.parse xs).isSome then part.resume site first else site+135) t a ∧
      Restores w t ∧ FieldResult v m a origin len (v 2+part.offset) part.width (part.parse xs) := by
  have call : Link.AtPC text domain s (fuel+part.steps) (part.target word byte)
      (put (part.setup rv w) 1 (address (part.call site first+2))) m := by
    apply hit.then_tail image (by cases part <;> decide)
    rw [code.setup, Replay.direct_call (code.call part first)]
  obtain ⟨same, rd, out⟩ := part.args bounds sp (address (part.call site first+2))
  obtain ⟨cost, t, a, back, abi, status, result⟩ :=
    FieldPart.invoke uleb octet bounds input call (pc := part.call site first+2) rfl rd out
  have branch := code.check part first t
  refine ⟨cost+1, t, a, ?_, fun k ne quiet => (abi k quiet).trans (same k ne quiet), result⟩
  apply back.then_tail image (by decide)
  cases valid : (part.parse xs).isSome <;> simp [status, valid] at branch ⊢ <;> exact branch

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
