import RegScript.RVSpills

/-! Both emitters save the return address and all twelve callee-saved
registers at the same offsets. Each image still has to prove that
its prologue and epilogue implement these transcripts. -/
namespace RegScript.RV64.FullFrame

/-- (Register number, byte offset from the adjusted stack pointer). -/
def spills : List (Nat × Nat) :=
  [(1,104), (8,96), (9,88), (18,80), (19,72), (20,64), (21,56),
   (22,48), (23,40), (24,32), (25,24), (26,16), (27,8)]

def saves (s : Registers) (f : Nat) := Spill.saves s f spills
def loads (s : Registers) (f : Nat) := Spill.loads s f spills

theorem intact {s r : Registers} {value : Nat}
    (fixed : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i → s i = r i) :
    Preserved r (put (Spill.reset r spills (put s 10 value)) 2 (r 2)) := by
  intro i ok
  by_cases sp : i = 2
  · simp [put, sp]
  rw [put, if_neg sp]
  apply Spill.reset_eq
  by_cases stable : i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i
  · left
    rw [put, if_neg (by omega), fixed i stable]
  · right
    simp [volatile] at ok
    simp [spills]
    omega

theorem saves_consistent (r : Registers) (f : Nat) (mem : RAM) :
    consistent (saves r f) mem := by trivial

theorem applyStores_loads (r : Registers) (f : Nat) (mem : RAM) :
    applyStores (loads r f) mem = mem := rfl

theorem within : ∀ x ∈ spills, x.2 + 8 ≤ 112 := by decide +kernel

theorem saves_outside (r : Registers) (f : Nat) (mem : RAM) (p : Nat)
    (outside : p < f ∨ f+112 ≤ p) :
    applyStores (saves r f) mem p = mem p := by
  apply Spill.untouched_byte (fields := spills)
  intro x hx
  have bound := within x hx
  omega

/-- Every epilogue load returns the register value written in the
prologue, even when intervening operations modified other memory. -/
theorem loads_consistent {r : Registers} {f : Nat} {mem after : RAM}
    (fits : ∀ i, r i < 2^64)
    (agree : ∀ p, f ≤ p → p < f+112 → after p = applyStores (saves r f) mem p) :
    consistent (loads r f) after :=
  Spill.restore_fields fits within (by decide +kernel) agree

end RegScript.RV64.FullFrame
