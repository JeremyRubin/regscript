import WalkLayoutCalls

/-! Prove the actual call and status branch for every layout reader,
  including the distinct stack-relative contribution destination. -/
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

theorem LayoutRead.place (p : LayoutRead) : FieldSlot v (v 2+p.offset) p.width := by
  cases p <;> simp only [FieldSlot, offset, width, useWord, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem LayoutRead.args (p : LayoutRead) (bounds : FieldBounds domain v origin len) (sp : w 2 = v 2) (link : Nat) :
    let t := put (p.setup rv w) 1 link
    Restores w t ∧ t 10 = programReader v ∧ t 11 = v 2+p.offset := by
  cases p with
  | tag | bank => exact FieldPart.header.args bounds sp link
  | routines | capacity => exact FieldPart.extension.args bounds sp link
  | contribution =>
    have := bounds.room
    refine ⟨?_, ?_, ?_⟩
    · intro k ne quiet
      have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
      simp only [setup, put, ne, free, ↓reduceIte]
    · change rv.plus (w 2) (readerOffset rv) = _
      rw [sp, show readerOffset rv = 10064 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    change rv.plus (w 2) 32 = _
    rw [sp]
    exact Nat.mod_eq_of_lt (by omega)

theorem LayoutRead.invoke (uleb : Link.Leaf text word ulebBytes) (octet : Link.Leaf text byte rsByteBytes)
    (bounds : FieldBounds domain v origin len) (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (piece.target word byte) w m)
    (link : w 1 = address pc) (rd : w 10 = programReader v) (out : w 11 = v 2+piece.offset) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧ Preserved w t ∧
      t 10 = (if (piece.parse xs).isSome then 1 else 0) ∧
      FieldResult v m a origin len (v 2+piece.offset) piece.width (piece.parse xs) := by
  have place := piece.place (v := v)
  cases piece with
  | tag | routines => exact ⟨_, input.octet octet bounds hit link rd out place⟩
  | _ => exact ⟨_, input.uleb uleb bounds hit link rd out place⟩

theorem LayoutCalls.read (code : LayoutCalls (loadLinked text 0) site word byte)
    (image : Link.Image text) (uleb : Link.Leaf text word ulebBytes) (octet : Link.Leaf text byte rsByteBytes)
    (bounds : FieldBounds domain v origin len) (sp : w 2 = v 2)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (piece.entry site) w m) :
    ∃ steps t a, Link.AtPC text domain s steps
        (if (piece.parse xs).isSome then piece.resume site else site+135) t a ∧
      Restores w t ∧ FieldResult v m a origin len (v 2+piece.offset) piece.width (piece.parse xs) := by
  have call : Link.AtPC text domain s (fuel+piece.steps) (piece.target word byte)
      (put (piece.setup rv w) 1 (address (piece.call site+2))) m := by
    apply hit.then_tail image (by cases piece <;> decide)
    rw [code.setup, Replay.direct_call (code.call piece)]
  obtain ⟨same, rd, out⟩ := piece.args bounds sp (address (piece.call site+2))
  obtain ⟨cost, t, a, back, abi, status, result⟩ :=
    LayoutRead.invoke uleb octet bounds input call (pc := piece.call site+2) rfl rd out
  have branch := code.check piece t
  refine ⟨cost+1, t, a, ?_, fun k ne quiet => (abi k quiet).trans (same k ne quiet), result⟩
  apply back.then_tail image (by decide)
  cases valid : (piece.parse xs).isSome <;> simp [status, valid] at branch ⊢ <;> exact branch

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
