import InputDebitPay
import RegScript.ChargePrograms

/-! Recover the initial work pair and the untouched machine fields from
  the two linked word stores. Only the receipt's first eight bytes change. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : RAM} {base n len : Nat} {ticks : UInt32}

def entryWork (len : Nat) (ticks : UInt32) : CSource.Charge.Work :=
  ⟨(Compute.entry len).toUInt32, ticks - (Compute.entry len).toUInt32⟩

theorem debitRAM.same {k : Nat} (away : k < base+96 ∨ base+104 ≤ k) :
    debitRAM m base len ticks k = m k := by
  unfold debitRAM
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem debitRAM.keep : SetupWrites base (debitRAM m base len ticks) m :=
  fun _ away => debitRAM.same (by omega)

theorem debitRAM.read (n offset : Nat) (away : offset+n ≤ 96 ∨ 104 ≤ offset) :
    readLE (debitRAM m base len ticks) n (base+offset) = readLE m n (base+offset) :=
  read_same _ _ fun k lo hi => debitRAM.same (by omega)

theorem debitRAM.work (m : RAM) (base : Nat) (enough : Compute.entry len ≤ ticks.toNat) :
    readLE (debitRAM m base len ticks) 4 (base+96) = (entryWork len ticks).spent.toNat ∧
    readLE (debitRAM m base len ticks) 4 (base+100) = (entryWork len ticks).remaining.toNat := by
  have := ticks.toNat_lt
  have fits : Compute.entry len < 2^32 := by omega
  have conv := UInt32.toNat_ofNat_of_lt' fits
  have le : (Compute.entry len).toUInt32 ≤ ticks := by
    simpa [UInt32.le_iff_toNat_le, conv] using enough
  unfold debitRAM
  dsimp only [entryWork]
  rw [UInt32.toNat_sub_of_le _ _ le, conv]
  constructor
  · exact (read_same _ _ fun k lo hi => store_outside _ _ _ _ _ (by omega)).trans
      (read_store _ _ _ _ fits)
  exact read_store _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
