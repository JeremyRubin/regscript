import BatchDebit

/-! Rounding, debit arithmetic and the two modified counter words
  shared by REPEAT and charged execution handlers. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

def units (op : Alu) (n : Nat) := op.right (op.plus n 7) 3

def bodyCost (work : Work) (n : Nat) : Work :=
  ⟨work.spent+n.toUInt32, work.remaining-n.toUInt32⟩

def receipt (v : Registers) (m : RAM) (work : Work) :=
  storeLE (storeLE m 4 (v 10+16) work.spent.toNat) 4 (v 10+20) work.remaining.toNat

theorem units_eq (n : UInt8) : units rv n.toNat = VM.units n.toNat := by
  exact (show ∀ j : Fin 256, units rv j.val = VM.units j.val by decide +kernel) n.toFin

theorem units_bound (n : UInt8) : VM.units n.toNat ≤ 32 := by
  have := n.toNat_lt
  unfold VM.units
  omega

theorem add_units (x : UInt32) {n : Nat} (small : n ≤ 32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

theorem sub_units (x : UInt32) {n : Nat} (enough : n ≤ x.toNat) :
    rv.low (rv.subWord x.toNat n) = (x-n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have le : n.toUInt32 ≤ x := by rwa [UInt32.le_iff_toNat_le, cast]
  simp only [rv, subw, sx, UInt32.toNat_sub_of_le _ _ le, cast]
  split <;> omega

theorem receipt_outside (v : Registers) (m : RAM) (work : Work) (i : Nat)
    (away : i < v 10+16 ∨ v 10+24 ≤ i) : receipt v m work i = m i := by
  unfold receipt
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
