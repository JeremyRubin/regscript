import RegScript.Nano.FourH.Groups
import RegScript.Nano.FourH.Kraft
import RegScript.FourHWire
import RegScript.Nano.Arithmetic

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

private def packedComplete (code : Code) (limit : Nat) :=
  !(lt (kraftSlots code limit) (2^limit) || lt (2^limit) (kraftSlots code limit))

private theorem packedComplete_eq (code : Code) (limit : Nat) :
    packedComplete code limit = decide (FourHWire.kraftSlots code limit = 2^limit) := by
  rw [packedComplete, kraftSlots_eq]
  rcases Nat.lt_trichotomy (FourHWire.kraftSlots code limit) (2^limit) with lo | eq | hi
  · simp [lo, Nat.ne_of_lt lo]
  · simp [eq]
  · simp [hi, Nat.ne_of_gt hi]

def complete (code : Code) (limit : Nat) :=
  if 2*2^limit < 2^64 ∧ (List.finRange limit).all (fun i => code[i.val+1]!.size < 2^64) then
    Auth.Kraft.check code limit
  else packedComplete code limit

theorem complete_eq (code : Code) (limit : Nat) :
    complete code limit = decide (FourHWire.kraftSlots code limit = 2^limit) := by
  unfold complete
  split
  · rename_i ok
    exact Auth.Kraft.complete_eq _ _ ok.1 fun i => of_decide_eq_true
      (List.all_eq_true.mp ok.2 i (List.mem_finRange i))
  · apply packedComplete_eq

@[csimp] private theorem complete_packed : complete = packedComplete := by
  funext code n; rw [complete_eq, packedComplete_eq]

private def packedTable (widths : Array Nat) (limit : Nat) : Option Code := do
  let code ← byWidth widths limit
  if complete code limit then return code else none

private theorem packedTable_eq : packedTable = FourHWire.codeTable := by
  funext widths limit
  unfold packedTable FourHWire.codeTable
  rw [byWidth_eq]
  cases result : FourHWire.byWidth widths limit <;> simp [complete_eq]

def codeTable (widths : Array Nat) (limit : Nat) : Option Code :=
  if limit ≤ 15 ∧ widths.size < 2^64 ∧ widths.all (fun w => w < 2^64) then Auth.Groups.table widths limit
  else packedTable widths limit

theorem codeTable_eq : codeTable = FourHWire.codeTable := by
  funext widths limit
  unfold codeTable
  split
  · rename_i h
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) h.1
    exact Auth.Groups.table_eq _ _ h.2.2 h.2.1 (by omega)
  · rw [packedTable_eq]

@[csimp] private theorem codeTable_packed : codeTable = packedTable := codeTable_eq.trans packedTable_eq.symm

end RegScript.NanoBase.Huffman
