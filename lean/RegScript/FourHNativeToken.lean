import RegScript.FourHNativeReader
import RegScript.FourHNativeSlots

set_option linter.unusedSimpArgs false

/-! The native token branches on the literal symbol and otherwise splits
the alphabet into a length slot and a recent-distance kind. Each slot
is evaluated from Clang's constant arrays and the actual word lookahead. -/
namespace RegScript.FourHNative
open FourHWire (Code Cursor Read)
open FourH (Distance Token)

private def tokenSpelling (literals : Nat) :=
  "Token read_token(Bits &bits, const Code &literals, const Code &distances) {\n    const unsigned int symbol = literals.read(bits);\n    if (symbol < " ++ toString literals ++ ")\n        return {0, symbol, 0};\n    const unsigned int kind = (symbol - " ++ toString literals ++ ") / LENGTH_BITS.size();\n    const unsigned int slot = (symbol - " ++ toString literals ++ ") % LENGTH_BITS.size();\n    const unsigned int length = LENGTH_BASE[slot] + bits.get(LENGTH_BITS[slot]);\n    if (kind)\n        return {length, 0, kind};\n    const unsigned int ds = distances.read(bits);\n    return {length, DIST_BASE[ds] + bits.get(DIST_BITS[ds]), 0};\n}"

elab "nativeLiteralCount!" : term => do
  let src ← cppDeclaration "read_token" (← Lean.getFileName)
  unless src = tokenSpelling 256 do throwError "unsupported 4h token grammar"
  return Lean.mkNatLit 256

private def slotValue (table : Array (Nat × Nat)) (idx : Nat) : Read Nat := fun c => do
  let (base,width) ← table[idx]?
  if c.bit+width ≤ c.bytes.size*8 then
    some (base+peek c width, {c with bit := c.bit+width})
  else none

private theorem slot_eq (table : Array (Nat × Nat)) (idx : Nat)
    (small : ∀ p, table[idx]? = some p → p.2 ≤ 25) :
    slotValue table idx = FourHWire.readSlot table idx := by
  funext c
  cases hi : table[idx]? with
  | none =>
    simp only [slotValue, hi, FourHWire.readSlot, bind, StateT.bind]
    rfl
  | some p =>
    obtain ⟨base,width⟩ := p
    simp only [slotValue, hi, FourHWire.readSlot, bind, StateT.bind]
    change (if c.bit+width ≤ c.bytes.size*8 then some (base+peek c width, _) else none) =
      (FourHWire.bits width c).bind _
    rw [bits_eq_peek c (small _ hi)]
    split <;> rfl

private theorem length_slot (idx : Nat) :
    slotValue nativeLengthSlots idx = FourHWire.readSlot FourHWire.lengths idx := by
  rw [←native_slots.1]
  apply slot_eq
  rintro ⟨base,bits⟩ ok
  have := length_bounds (v := 0) ok (Nat.two_pow_pos _)
  omega

private theorem distance_slot (idx : Nat) :
    slotValue nativeDistanceSlots idx = FourHWire.readSlot FourHWire.distances idx := by
  rw [←native_slots.2]
  apply slot_eq
  rintro ⟨base,bits⟩ ok
  have := distance_bounds (v := 0) ok (Nat.two_pow_pos _)
  omega

private def recentKind : Nat → Option Distance
  | 1 => some .first
  | 2 => some .second
  | 3 => some .third
  | _ => none

/-- The native Huffman reads at the two call sites are supplied as read
actions, permitting the quick-table refinement to be substituted there. -/
def tokenFrom (literal distance : Read Nat) : Read (Token Distance) := do
  let s ← literal
  if s < nativeLiteralCount! then return .literal (UInt8.ofNat s)
  let k := (s-nativeLiteralCount!)/nativeLengthSlots.size
  let len ← slotValue nativeLengthSlots ((s-nativeLiteralCount!)%nativeLengthSlots.size)
  if k ≠ 0 then
    return .copy len (← liftM (m := Option) (recentKind k))
  return .copy len (.new (← slotValue nativeDistanceSlots (← distance)))

set_option maxRecDepth 8192 in
theorem token_eq (lit dist : Code) :
    tokenFrom (FourHWire.symbol lit) (FourHWire.symbol dist) = FourHWire.token lit dist := by
  unfold tokenFrom FourHWire.token
  have size : nativeLengthSlots.size = 36 := by decide +kernel
  simp only [size, length_slot, distance_slot]
  congr 1; funext s
  split
  · rfl
  · congr 1; funext len
    generalize (s-256)/36 = k
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => cases k <;> rfl

end RegScript.FourHNative
