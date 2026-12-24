import RegScript.CSource.Directory.Banks
import RegScript.ReleaseDirectory

namespace RegScript.CSource.DequeBanks
open ReleaseDirectory
open RestrictedC.Verifier.Batch (InitialCount)

def Plan.initial (p : Plan) (array : Bool) (cap : Nat) :=
  (if array then p.arrayCount else p.dequeCount).value cap

def Plan.bank (p : Plan) (used code cap : Nat) (array : Bool) : Option Bank := do
  guard (code ≠ 0 ∧ code ≤ p.widthRanges * p.valueBytes ∧ cap ≠ 0)
  let variableWidth := code > p.valueBytes
  let width := if variableWidth then code - p.valueBytes else code
  let stride := if variableWidth then width + p.lengthBytes else width
  guard (cap ≤ (p.arenaBytes - used) / stride)
  let count := p.initial array cap
  return ⟨used, cap, width + (if count ≠ 0 then 1024 else 0), stride, 0⟩

def make (used raw cap : Nat) :=
  let base := raw % 4096
  let array := base ≥ plan.arrayFlag
  (plan.bank used (if array then base - plan.arrayFlag else base) cap array).map
    fun b => {b with cursorCount := raw / 4096}

theorem fields : plan = ⟨0,2048,2,520,2,520000,.capacity,.empty⟩ := by
  apply Option.some.inj
  rw [← round_trip,decode_layout _ rfl]
  rfl

/-- The packed width word recovers the C width and initial live count
independently. Marking a bank as an array agrees with testing the bit
that the workspace allocator reads when deciding whether to zero it. -/
theorem descriptor {used code cap : Nat} {array : Bool} {b : Bank}
    (ok : plan.bank used code cap array = some b) :
    b.width = (if code > 520 then code - 520 else code) ∧
    b.array = array ∧ b.count = plan.initial array cap := by
  rw [fields] at ok ⊢
  simp only [Plan.bank, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,valid,_,_,value⟩ := ok
  have legal : code ≠ 0 ∧ code ≤ 1040 ∧ cap ≠ 0 := by
    simp [guard] at valid
    exact valid
  cases Option.some.inj value
  have narrow : (if 520 < code then code - 520 else code) < 1024 := by
    split <;> omega
  cases array <;>
    simp [Bank.width, Bank.count, Bank.array, Plan.initial, InitialCount.value,
      Nat.testBit_eq_decide_div_mod_eq, legal.2.2] <;> omega

end RegScript.CSource.DequeBanks
