import RegScript.Extensions.Alu
import RegScript.ReleasePartitions

/-! Operand layouts for the active leaf. The structural pass determines
the physical instruction extent before execution can check operand values.
The expanded fields are local to execution. In particular, neither offsets
nor CODEPOSITION depend on the expanded lengths. -/
namespace RegScript.Extensions.Packing
open ReleaseControl (Frame)

private inductive Layout where
  | base
  | marker
  | fixed (length : Nat)

def sliceTag (f : UInt8) : Bool :=
  f % 16 == 15 && f != 0x8f && f != 0xcf

private def layout (h : UInt8) (args : Bytes) : Layout :=
  if h = 0x54 then .fixed 2 else
  let field := args.headD 0
  match h.toNat / 16 with
  | 2 => if field = 0xff then .marker else .base
  | 3 => if sliceTag field then .fixed 2 else .base
  | 4 => .fixed 3
  | 7 => if field ≥ 0x80 then .fixed 4 else .base
  | 9 => if 0x62 ≤ field ∧ field < 0x80 then .fixed 2 else .base
  | 10 => if field ≥ 0x80 then .fixed 2 else .base
  | 13 =>
    if field = 0x37 ∨ field = 0x3f then .marker
    else if field ≥ 0x50 ∧ field % 16 = 15 then .fixed 2 else .fixed 1
  | _ => .base

/-- TXGET, tagged starting states and CHAIN have extension handlers.
All other packed families consult this layout before the ordinary scanner. -/
def scan (h : UInt8) (tail : Bytes) (fallback : Unit → Option Frame) : Option Frame :=
  match layout h tail with
  | .base => Alu.scan h tail fallback
  | .marker => some (.ordinary .success)
  | .fixed n => (Wire.fixed n tail).map Frame.ordinary

theorem scan_ordinary {h : UInt8} (family : h.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15])
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback =
      let tag := tail.headD 0
      if h.toNat / 16 = 4 then (Wire.fixed 3 tail).map Frame.ordinary
      else if h.toNat / 16 = 7 ∧ tag ≥ 0x80 then (Wire.fixed 4 tail).map Frame.ordinary
      else if h.toNat / 16 = 9 ∧ 0x62 ≤ tag ∧ tag < 0x80 then (Wire.fixed 2 tail).map Frame.ordinary
      else if h.toNat / 16 = 10 ∧ tag ≥ 0x80 then (Wire.fixed 2 tail).map Frame.ordinary
      else fallback () := by
  have neq : h ≠ 0x54 := by intro eq; subst h; revert family; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at family
  rcases family with f|f|f|f|f|f|f <;>
    simp [scan, layout, neq, f, Alu.scan]
  · by_cases tag : 128 ≤ tail.head?.getD 0 <;> simp only [tag, ↓reduceIte]
  · by_cases tag : 98 ≤ tail.head?.getD 0 ∧ tail.head?.getD 0 < 128 <;> simp only [tag, and_true, ↓reduceIte]
  · by_cases tag : 128 ≤ tail.head?.getD 0 <;> simp only [tag, ↓reduceIte]

theorem scan_slice {h : UInt8} (family : h.toNat / 16 = 3)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback = if sliceTag (tail.headD 0) then
      (Wire.fixed 2 tail).map Frame.ordinary else fallback () := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  simp only [scan, layout, neq, family, ↓reduceIte]
  cases sliceTag (tail.headD 0) <;> simp [Alu.scan, family]

theorem scan_alu {h : UInt8} (family : h.toNat / 16 = 8)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback = Alu.scan h tail fallback := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  simp [scan, layout, neq, family]

theorem scan_effect {h : UInt8} (family : h.toNat / 16 = 5)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback = if h = 0x54 then (Wire.fixed 2 tail).map Frame.ordinary else fallback () := by
  by_cases short : h = 0x54 <;> simp [scan, layout, short, family, Alu.scan]

theorem scan_constant {h : UInt8} (family : h.toNat / 16 = 2)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback =
      if tail.headD 0 = 0xff then some (.ordinary .success) else fallback () := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  by_cases tag : tail.headD 0 = 0xff <;>
    simp only [scan, layout, neq, family, tag, ↓reduceIte] <;> simp [Alu.scan, family]

theorem scan_unary {h : UInt8} (family : h.toNat / 16 = 13)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback =
      let k := tail.headD 0
      if k = 0x37 ∨ k = 0x3f then some (.ordinary .success)
      else if k ≥ 0x50 ∧ k % 16 = 15 then (Wire.fixed 2 tail).map Frame.ordinary
      else (Wire.fixed 1 tail).map Frame.ordinary := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  simp only [scan, layout, neq, family, ↓reduceIte]
  by_cases marker : tail.headD 0 = 0x37 ∨ tail.headD 0 = 0x3f
  · rw [if_pos marker, if_pos marker]
  rw [if_neg marker, if_neg marker]
  by_cases long : tail.headD 0 ≥ 0x50 ∧ tail.headD 0 % 16 = 15
  · rw [if_pos long, if_pos long]
  rw [if_neg long, if_neg long]

theorem scan_policy {h : UInt8} (family : h.toNat / 16 = 11)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback = fallback () := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  simp [scan, layout, neq, family, Alu.scan]

theorem scan_reserved {h : UInt8} (reserved : h.toNat / 16 = 15)
    (tail : Bytes) (fallback : Unit → Option Frame) :
    scan h tail fallback = fallback () := by
  have neq : h ≠ 0x54 := by intro eq; subst h; contradiction
  simp [scan, layout, neq, reserved, Alu.scan]

theorem scan_cases {h : UInt8} {tail : Bytes} {fallback : Unit → Option Frame} {f : Frame}
    (hit : scan h tail fallback = some f) :
    fallback () = some f ∨ f = .ordinary .success ∨
      ∃ args rest, tail = args ++ rest ∧ f = .ordinary (.op args rest) := by
  unfold scan at hit
  split at hit
  · rcases Alu.scan_cases hit with ⟨base,_⟩ | rfl | ⟨x,y,rest,rfl,rfl,_,_⟩
    · exact .inl base
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨[x,y],rest,rfl,rfl⟩)
  · exact .inr (.inl (Option.some.inj hit).symm)
  · obtain ⟨fr,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [Wire.CPolicyFrame.fixed_prefix] at read
    split at read <;> cases read
    exact .inr (.inr ⟨_,_,(List.take_append_drop ..).symm,rfl⟩)

/-- The three SIGHASH rows encode literal flags and register operands.
The low nibble of a register row must name one of the fifteen registers. -/
private def sighash (row low : UInt8) : Option UInt8 := do
  if row = 0 then
    guard (low % 8 ≠ 4)
    return low % 4 + (low / 4 % 2) * 128 + (low / 8) * 64
  guard (low < 15)
  return 16 + low + (row - 1) * 64

private def unary (h : UInt8) (args : Bytes) : Option (UInt8 × Bytes) := do
  let tag :: rest := args | none
  let row := tag / 16
  let low := tag % 16
  if row < 3 then return (h,[← sighash row low])
  if row = 3 then
    guard (low < 7)
    return (0x20 + h % 16,[0xff,low])
  let sel ← if low < 15 then pure low else do
    let [sel] := rest | none
    guard (sel ≥ 15)
    pure sel
  let policy := 0xb0 + h % 16
  if 5 ≤ row ∧ row < 8 then return (policy,[0x2e,sel,row - 5])
  if 8 ≤ row ∧ row < 11 then return (policy,[0x2d,sel,row - 8])
  let kind ← match row with
    | 11 => some 0x2c
    | 12 => some 0x29
    | 13 => some 0x28
    | 14 => some 0x0b
    | 15 => some 0x0a
    | _ => none
  return (policy,[kind,sel])

def shortSlice (flags start len : UInt8) : Bool :=
  if flags % 16 = 15 then false else
  let mode := flags / 16
  (mode == 3 && ((start < 64 && len == 1) || (start == 0 && 2 ≤ len && len ≤ 56))) ||
    ((mode == 4 || mode == 12) && start == 0 && 1 ≤ len && len ≤ 48)

def slice (args : Bytes) : Option Bytes := do
  match args with
  | [f,s,n] =>
    guard (!shortSlice f s n)
    return args
  | [f,pair] =>
    let reg := pair / 16
    guard (reg < 15)
    let field := (f / 16 % 4) * 16 + pair % 16
    if f < 0x40 then return [0x30+reg,field,1]
    if f < 0x80 then
      guard (2 ≤ field ∧ field ≤ 56)
      return [0x30+reg,0,field]
    return [(if f < 0xc0 then 0x40 else 0xc0) + reg,0,field-15]
  | _ => none

private def bits (args : Bytes) : Option Bytes := do
  let [hi,lo,shift] := args | none
  let width := 1 + hi / 128 + 2 * (lo / 128) + 4 * (shift / 128)
  return [hi % 128,lo % 128,shift % 128,width]

private def digits (args : Bytes) : Option Bytes := do
  match args with
  | [f,k] => return [f-0x62,k,0]
  | [f,_,offset] =>
    guard (f ≥ 30 ∨ offset ≠ 0)
    return args
  | _ => none

private def reduce (args : Bytes) : Option Bytes := do
  match args with
  | [x,f] => return [x%128,f/8,f%8]
  | [_,rhs,flags] =>
    guard (rhs ≥ 32 ∨ flags ≥ 8)
    return args
  | _ => none

def regOrWitness (sel : UInt8) : Bool := sel < 15 || sel == 255

def node (tag : UInt8) : UInt8 := if tag % 16 = 15 then 255 else tag % 16

private def path (args : Bytes) : Option Bytes := do
  match args with
  | [pre,pair,mode,widths] =>
    guard (pair / 16 < 15)
    return [pre%128,pair/16,mode,widths,node pair]
  | [_,index,_,_,initial] =>
    guard (index ≥ 15 ∨ !regOrWitness initial)
    return args
  | _ => none

/-- The wire's short signature check packs the expectation and three
registers into four nibbles. A source nibble of 15 is never a register. -/
private def schnorr (args : Bytes) : Option (UInt8 × Bytes) := do
  let [a,b] := args | none
  guard (a % 16 < 15 ∧ b / 16 < 15 ∧ b % 16 < 15)
  return (0xb0 + a / 16,[0x24,a % 16,b / 16,b % 16])

def operands (h : UInt8) (args : Bytes) : Option (UInt8 × Bytes) := do
  if h = 0x54 then return ← schnorr args
  match h.toNat / 16 with
  | 3 => return (h,← slice args)
  | 4 => return (h,← bits args)
  | 7 => return (h,← path args)
  | 9 => return (h,← digits args)
  | 10 => return (h,← reduce args)
  | 11 =>
    if let [0x24,key,sig,msg] := args then
      guard (key ≥ 15 ∨ sig ≥ 15 ∨ msg ≥ 15)
    return (h,args)
  | 13 => unary h args
  | _ => Alu.operands h args

theorem operands_schnorr (x y : UInt8) :
    operands 0x54 [x,y] = if x%16 < 15 ∧ y/16 < 15 ∧ y%16 < 15 then
      some (0xb0+x/16,[36,x%16,y/16,y%16]) else none := by
  by_cases ok : x%16 < 15 ∧ y/16 < 15 ∧ y%16 < 15 <;>
    simp [operands, schnorr, guard, ok]

theorem operands_long_schnorr {h : UInt8} (family : h.toNat/16 = 11) (l r q : UInt8) :
    operands h [36,l,r,q] = if l < 15 ∧ r < 15 ∧ q < 15 then none else some (h,[36,l,r,q]) := by
  have other : h ≠ 0x54 := by rintro rfl; contradiction
  by_cases ok : l ≥ 15 ∨ r ≥ 15 ∨ q ≥ 15
  · have no : ¬(l < 15 ∧ r < 15 ∧ q < 15) := by
      simp only [ge_iff_le, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at ok ⊢
      omega
    rw [if_neg no]
    simp [operands, other, family, guard, ok]
  have all : l < 15 ∧ r < 15 ∧ q < 15 := by
    simp only [ge_iff_le, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at ok ⊢
    omega
  rw [if_pos all]
  simp [operands, other, family, guard, ok]

end RegScript.Extensions.Packing
