import RegScript.FourHWire
import RegScript.NanoArithmetic

namespace RegScript.NanoBase.Huffman
open FourHWire (Code)
open Arithmetic

/-- Group each symbol by width in wire order. Width zero consumes a
symbol without installing a table entry. -/
def groupRows (widths : Array Nat) (limit : Nat) (rows : Code) (symbol : Nat) :
    Nat → Option Code
  | 0 => some rows
  | left+1 => do
    let w := widths[symbol]!
    guard (!lt limit w)
    let next := if lt 0 w then rows.modify w (·.push symbol) else rows
    groupRows widths limit next (add symbol 1) left

theorem groupRows_eq : groupRows = FourHWire.groupRows := by
  funext widths limit rows sym left
  induction left generalizing rows sym with
  | zero => rfl
  | succ left ih =>
    by_cases zero : widths[sym]! = 0
    · simp [groupRows, FourHWire.groupRows, lt_eq, add_eq, ih, zero]
    · have positive : 0 < widths[sym]! := Nat.pos_of_ne_zero zero
      simp [groupRows, FourHWire.groupRows, lt_eq, add_eq, ih, zero, positive]

def byWidth (widths : Array Nat) (limit : Nat) : Option Code :=
  groupRows widths limit (Array.replicate (add limit 1) #[]) 0 widths.size

theorem byWidth_eq : byWidth = FourHWire.byWidth := by
  funext widths limit
  simp only [byWidth, FourHWire.byWidth, groupRows_eq, add_eq]

def kraftSlots (code : Code) (limit : Nat) : Nat := Id.run do
  let mut used := 0
  for w in [1:add limit 1] do
    used := add used (mul code[w]!.size (2 ^ sub limit w))
  return used

theorem kraftSlots_eq : kraftSlots = FourHWire.kraftSlots := by
  funext code limit
  simp only [kraftSlots, FourHWire.kraftSlots, add_eq, mul_eq, sub_eq]

def codeTable (widths : Array Nat) (limit : Nat) : Option Code := do
  let code ← byWidth widths limit
  let slots := kraftSlots code limit
  if lt slots (2^limit) || lt (2^limit) slots then none else return code

theorem codeTable_eq : codeTable = FourHWire.codeTable := by
  funext widths limit
  unfold codeTable FourHWire.codeTable
  rw [byWidth_eq, kraftSlots_eq]
  cases h : FourHWire.byWidth widths limit with
  | none => rfl
  | some code =>
    simp only [bind, Option.bind_some, lt_eq, Bool.or_eq_true, decide_eq_true_eq]
    by_cases eq : FourHWire.kraftSlots code limit = 2^limit
    · simp [eq]
    · have cases : FourHWire.kraftSlots code limit < 2^limit ∨ 2^limit < FourHWire.kraftSlots code limit := by omega
      simp [eq, cases]

end RegScript.NanoBase.Huffman
