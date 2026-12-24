import WalkLayoutDefaultCode

/-! Recover the exact packed stores of the implicit deque. All caller
  registers used by subsequent descriptor decoding remain available. -/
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

private theorem defaultValues (op : Alu) (w : Registers) (workspace : Nat) :
    let t := defaultRegs op w workspace
    Restores w t ∧ t 13 = op.plus 520192 (2^64-192) ∧ t 11 = op.plus workspace 2046 ∧
      t 12 = op.left (op.plus 0 125) 35 ∧ t 10 = op.plus (op.left (op.plus 0 65) 35) 520 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
  simp only [defaultRegs, put, free, ↓reduceIte]

private theorem defaultAddresses (args : TableArgs domain v w)
    (bounds : FieldBounds domain v origin len) :
    rv.plus (w 20) (2^64-4) = v 2+9724 ∧ rv.plus (w 20) 4 = v 2+9732 ∧
      rv.plus (w 20) 16 = v 2+9744 ∧ rv.plus (w 20) (2^64-1544) = poolBase v ∧
      rv.plus (w 20) (2^64-1536) = poolBase v+8 ∧
      rv.plus (w 20) (2^64-1528) = poolBase v+16 := by
  have := bounds.room
  have := args.state
  have := args.base
  simp only [rv, add, poolBase]
  omega

theorem ImplicitBank.run (code : ImplicitBank (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-164) w m)
    (pointer : Cell domain v m 8 (v 10) workspace) (room : workspace+2046 < 2^64) :
    ∃ t, Link.AtPC text domain s (fuel+16) (site-148) t (defaultBankRAM v m workspace) ∧
      Restores w t := by
  have source : rv.plus (w 8) 0 = v 10 := by
    have := pointer.fits
    rw [args.machine]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨count, size, lengths, cap, data, width⟩ := defaultAddresses args bounds
  obtain ⟨same, total, ptr, capacity, stride⟩ := defaultValues rv w workspace
  refine ⟨_, ?_, same⟩
  apply hit.then_segment image (by decide)
  rw [code.setup, source]
  refine Link.Reaches.load pointer.mapped pointer.read ?_
  dsimp only
  rw [count, size, lengths, cap, data, width, total, ptr, capacity, stride,
    show rv.plus workspace 2046 = workspace+2046 from Nat.mod_eq_of_lt room]
  iterate 6 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
