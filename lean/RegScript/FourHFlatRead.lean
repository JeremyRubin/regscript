import RegScript.FourHWire

/-! The slow native path uses an offset into a packed symbol table.
The reference reader indexes an independent row at the matching width. -/
namespace RegScript.FourHNative
open FourHWire

structure FlatCode where
  count : Nat → Nat
  symbols : Nat → Nat

def symbolOffset (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | w+1 => symbolOffset count w + count w

/-- Width zero is omitted. Unused locations in the packed array are arbitrary. -/
def FlatCode.represents (f : FlatCode) (rows : Code) : Prop :=
  (∀ w, f.count w = (rows[w]?.getD #[]).size) ∧
  ∀ w i, i < f.count w → f.symbols (symbolOffset f.count w + i) = (rows[w]!.getD i 0)

def FlatCode.walk (f : FlatCode) (width prefixCode first index : Nat) :
    Nat → Read Nat
  | 0 => failure
  | left+1 => do
    let p := 2*prefixCode + (← bits 1)
    if p < first+f.count width then return f.symbols (index+p-first)
    f.walk (width+1) p (2*(first+f.count width)) (index+f.count width) left

private theorem row_len {f : FlatCode} {rows : Code} (rep : f.represents rows)
    {w : Nat} (bound : w < rows.size) : f.count w = rows[w]!.size := by
  simpa [bound] using rep.1 w

theorem flat_walk_eq (f : FlatCode) (rows : Code) (rep : f.represents rows)
    (w p first n : Nat) (inRows : w+n ≤ rows.size) (lower : first ≤ 2*p) :
    f.walk w p first (symbolOffset f.count w) n = walkSymbol rows w p first n := by
  induction n generalizing w p first with
  | zero => rfl
  | succ n ih =>
    funext c
    have within : w < rows.size := by omega
    have size := row_len rep within
    simp only [FlatCode.walk, walkSymbol, StateT.bind, bind, pure]
    cases h : bits 1 c with
    | none => rfl
    | some step =>
      obtain ⟨b,c'⟩ := step
      simp only [Option.bind_some, size]
      by_cases hit : 2*p+b < first+rows[w]!.size
      · simp only [hit, if_true]
        have k : 2*p+b-first < f.count w := by omega
        have sym := rep.2 w (2*p+b-first) k
        have addr : symbolOffset f.count w + (2*p+b) - first =
            symbolOffset f.count w + (2*p+b-first) := by omega
        rw [addr, sym]
        simp [Array.getD, show 2*p+b-first < rows[w]!.size by omega]
      · simp only [hit, if_false]
        rw [← size, ← symbolOffset]
        rw [ih _ _ _ (by omega) (by omega), size]

theorem flat_symbol_eq (f : FlatCode) (rows : Code) (rep : f.represents rows)
    (positive : 0 < rows.size) (zero : f.count 0 = 0) :
    f.walk 1 0 0 0 (rows.size-1) = symbol rows := by
  simpa [symbolOffset, zero, symbol] using
    flat_walk_eq f rows rep 1 0 0 (rows.size-1) (by omega) (by omega)

/-- The fixed native loop may visit extra zero-count widths after the last
reference row. Such a tail cannot accept, even when more bits are present. -/
private theorem zero_tail (f : FlatCode) (w p first off n : Nat)
    (empty : ∀ j ≥ w, f.count j = 0) (lower : first ≤ 2*p) :
    f.walk w p first off n = failure := by
  induction n generalizing w p first off with
  | zero => rfl
  | succ n ih =>
    funext c
    simp only [FlatCode.walk, StateT.bind, bind, empty w (by omega), Nat.add_zero]
    cases h : bits 1 c with
    | none => rfl
    | some pair =>
      obtain ⟨b,c1⟩ := pair
      simp only [Option.bind_some, if_neg (show ¬2*p+b < first by omega)]
      rw [ih _ _ _ _ (fun j hj => empty j (by omega)) (by omega)]
      rfl

theorem walk_extra (f : FlatCode) (w p first off n extra : Nat)
    (empty : ∀ j ≥ w+n, f.count j = 0) (lower : first ≤ 2*p) :
    f.walk w p first off (n+extra) = f.walk w p first off n := by
  induction n generalizing w p first off with
  | zero => simpa [FlatCode.walk] using zero_tail f w p first off extra (by simpa using empty) lower
  | succ n ih =>
    funext c
    simp only [Nat.succ_add, FlatCode.walk, StateT.bind, bind]
    cases h : bits 1 c with
    | none => rfl
    | some pair =>
      obtain ⟨b,c1⟩ := pair
      simp only [Option.bind_some]
      split
      · rfl
      · rw [ih _ _ _ _ (fun j hj => empty j (by omega)) (by omega)]

end RegScript.FourHNative
