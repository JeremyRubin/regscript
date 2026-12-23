import RegScript.BankPlan
import RegScript.CSource.Directory.Control
import RegScript.CSource.Directory.Placement

namespace RegScript.ReleaseDirectory
open CSource

theorem Directory.cursorBanks_length (d : Directory) :
    d.cursorBanks.length = (d.banks.map Bank.cursorCount).sum := by
  unfold Directory.cursorBanks
  generalize d.banks = bs
  generalize (0 : Nat) = start
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih => simp [List.zipIdx_cons, ih]

private theorem plan_bound {start last : Nat} {banks : List Bank} (h : Plan start banks last) :
    last ≤ DequeBanks.plan.arenaBytes := by
  rw [DequeBanks.fields]
  induction banks generalizing start with
  | nil => exact h.2
  | cons _ _ ih => exact ih h.2.2

/-- The storage decoder checks that ages use the workspace's uint16_t order
array and that the bank allocation starts at offset zero. Each size fits
its own backing even when all 255 cursor slots are declared. -/
theorem cursor_storage {program : Bytes} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) :
    DequeControl.plan.storage.cursorWidth * d.cursorBanks.length ≤
        2 * (cEnumValue! "RS_STACK_LIMIT") ∧
    DequeControl.plan.storage.cursorFill = 0 ∧
    d.bankBytes ≤ DequeBanks.plan.arenaBytes ∧
    cost = d.header.banks + d.header.routines := by
  have limit := plan_bound (parse_plan ok)
  rw [Directory.cursorBanks_length, DequeControl.dimensions.2]
  simp only [parse, layout, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨h,w⟩,_,⟨⟨bs,used,w'⟩,_,⟨_,slots,⟨⟨entries,body⟩,_,⟨⟨defs,main⟩,_,eq⟩⟩⟩⟩⟩ := ok
  rcases Option.some.inj eq with ⟨⟩
  refine ⟨?_,DequeControl.cursorFill_eq,limit,rfl⟩
  have bound : (bs.map Bank.cursorCount).sum ≤ 255 := by
    simpa [guard] using slots
  exact Nat.le_trans (Nat.mul_le_mul_left 4 bound) (by decide)

end RegScript.ReleaseDirectory
