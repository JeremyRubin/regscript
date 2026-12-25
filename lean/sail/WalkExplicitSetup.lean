import WalkExplicitEntry

/-! Discharge the loop constants, both initial stores, and the
  zero extension of the bank count for every decoded header. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

private theorem setupValues (op : Alu) (w : Registers) :
    let t := bankSetup op w
    BankSaved w t ∧ t 18 = op.plus 0 0 ∧ t 21 = op.right (op.left (w 10) 32) 32 ∧
      t 22 = op.plus (w 2) (op.plus 8192 1584) ∧ t 23 = op.plus (w 2) (op.plus 8192 4) ∧
      t 24 = op.plus 0 255 ∧ t 25 = op.plus 0 2047 ∧ t 26 = op.plus 0 (2^64-1040) ∧
      t 27 = op.plus 520192 (2^64-192) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro k quiet free
  have scratch : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp at free
  simp only [bankSetup, put, scratch, free, ↓reduceIte]

private theorem setupRegs (args : TableArgs domain v w)
    (bounds : FieldBounds domain v origin len) (count : w 10 = n) (small : n ≤ 64) :
    BankSaved w (bankSetup rv w) ∧ BankRegs v (bankSetup rv w) 0 n := by
  obtain ⟨saved, index, size, base, slot, limit, array, range, arena⟩ := setupValues rv w
  have := bounds.room
  rw [args.sp] at base slot
  rw [count] at size
  refine ⟨saved, index, size.trans ?_, base.trans ?_, slot.trans ?_, limit, array, range, arena⟩
  · simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · exact Nat.mod_eq_of_lt (show v 2+9776 < 2^64 by omega)
  · exact Nat.mod_eq_of_lt (show v 2+8196 < 2^64 by omega)

theorem BankSetup.enter (code : BankSetup (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-286) w m)
    (count : w 10 = n) (small : n ≤ 64) :
    ∃ t, Link.AtPC text domain s (fuel+17) (site-261) t (bankStartRAM v m n) ∧
      BankSaved w t ∧ BankRegs v t 0 n := by
  refine ⟨_, ?_, setupRegs args bounds count small⟩
  have := bounds.room
  have first : rv.plus (v 2+9728) (2^64-4) = v 2+9724 := by simp only [rv, add]; omega
  have size : rv.plus (v 2+9728) 4 = v 2+9732 := Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.start, args.baseAddress, first, size, count]
  exact Link.Reaches.store (show rv.low n = n from Nat.mod_eq_of_lt (by omega))
    (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

theorem bankStartRAM.writes : BankWrites v (bankStartRAM v m n) m := by
  intro k b d _ _ _
  unfold bankStartRAM
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem bankStartRAM.input (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs) :
    FieldReader v (bankStartRAM v m n) origin len xs := by
  have := bounds.apart
  apply input.keep
  intro k inside
  unfold programReader at inside
  unfold bankStartRAM
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
