import RegScript.Wire

namespace RegScript.Wire.CPolicyFrame

/-- Values 0 through 3 count fixed operands after the kind. 4 through 8
identify CONST, IF, LOADCURVE, SIGSITE and unconditional success. -/
@[export regscript_policy_format]
def format (k : UInt8) : UInt8 :=
  if k == 0x10 || k == 0x21 || k == 0x22 || k ≥ 0x2a then 8 else
  match k with
  | 0 => 4 | 0x14 => 5 | 0x23 => 6 | 0x1b => 7
  | 1 | 0x16 | 0x1a => 0
  | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 0x25 | 0x26 | 0x27 => 2
  | 0x20 | 0x24 => 3
  | _ => 1

@[export regscript_policy_requires_zero]
def requiresZero (k : UInt8) : Bool :=
  (0x11 ≤ k && k ≤ 0x14) || k == 0x19 || (0x1b ≤ k && k ≤ 0x1f) || k == 0x23

private def rawFormat (k : Nat) : Nat :=
  if k = 0x10 || k = 0x21 || k = 0x22 || k ≥ 0x2a then 8 else
  match k with
  | 0 => 4 | 0x14 => 5 | 0x23 => 6 | 0x1b => 7
  | 1 | 0x16 | 0x1a => 0
  | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 0x25 | 0x26 | 0x27 => 2
  | 0x20 | 0x24 => 3
  | _ => 1

private def rawZero (k : Nat) : Bool :=
  (0x11 ≤ k && k ≤ 0x14) || k = 0x19 || (0x1b ≤ k && k ≤ 0x1f) || k = 0x23

private theorem tables (k : UInt8) :
    (format k).toNat = rawFormat k.toNat ∧ requiresZero k = rawZero k.toNat := by
  have table : ∀ i : Fin 256, (format i.val.toUInt8).toNat = rawFormat i.val ∧
      requiresZero i.val.toUInt8 = rawZero i.val := by decide +kernel
  simpa using table ⟨k.toNat, k.toNat_lt⟩

/-- Interpret an opcode's framing class. Retain both ranges for IF and
return the exact operand prefix and untouched suffix for ordinary cases. -/
def framed (shape : Nat) (kind : UInt8) (args : Bytes)
    (readCompact : Bytes → Option (Nat × Bytes) := VM.readCompact) : Option Frame :=
  let wire := kind :: args
  match shape with
  | 4 => do
    let (n, _) ← readCompact args
    fixed (1 + compactWidth n + n) wire
  | 5 => do
    let cond :: sizes := args | none
    let (t, sizes) ← readCompact sizes
    let (f, bodies) ← readCompact sizes
    let (yes, rest) ← span t bodies
    let (no, rest) ← span f rest
    return .branch cond (3 + compactWidth t + compactWidth f) yes no rest
  | 6 => do
    let width :: desc := args | none
    if width != 0 then fixed (2 + 6 * width.toNat) wire
    else
      let (id, _) ← readCompact desc
      if id > 1 then return .success
      fixed (2 + compactWidth id) wire
  | 7 => fixed (if args.head? == some 0xfe then 3 else 2) wire
  | 8 => some .success
  | n => fixed (1 + n) wire

theorem frame_eq (header kind : UInt8) (args : Bytes) :
    policyFrame header (kind :: args) =
      if header != 0xb0 && requiresZero kind then some .success else
      framed (format kind).toNat kind args := by
  rw [(tables kind).1, (tables kind).2]
  simp only [policyFrame, rawFormat, rawZero]
  generalize kind.toNat = k
  split <;> split <;> first | rfl | (simp_all only [↓reduceIte]; rfl) | skip
  all_goals try simp_all only [↓reduceIte]
  split <;> first | rfl | (split <;> simp_all)
  rfl

theorem instruction_eq (header kind : UInt8) (args : Bytes) (family : header.toNat / 16 = 11) :
    frame header (kind :: args) =
      if header != 0xb0 && requiresZero kind then some .success else
      framed (format kind).toNat kind args := by
  simp [frame, family, frame_eq]

theorem fixed_prefix (n : Nat) (wire : Bytes) :
    fixed n wire = if n ≤ wire.length then some (.op (wire.take n) (wire.drop n)) else none := by
  by_cases h : n ≤ wire.length
  · simp [fixed, span, Nat.min_eq_left h, h]
  · have small : min n wire.length ≠ n := by omega
    simp [fixed, span, h, small]

@[export regscript_compact_field_width]
def fieldWidth (tag : UInt8) : UInt8 := if tag < 253 then 0 else if tag = 253 then 2 else if tag = 254 then 4 else 8

@[export regscript_compact_canonical]
def canonical (tag : UInt8) (n : UInt64) : Bool :=
  if tag < 253 then true else if tag = 253 then 253 ≤ n else if tag = 254 then 65536 ≤ n else 4294967296 ≤ n

@[export regscript_compact_add_byte]
def addByte (b : UInt8) (n : UInt64) : UInt64 := b.toUInt64 + 256 * n

private theorem digits_eq (bs : Bytes) :
    bs.foldr addByte 0 = UInt64.ofNat (VM.littleEndian bs) := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.foldr_cons, ih]
    apply UInt64.toNat.inj
    change (addByte b (UInt64.ofNat (VM.littleEndian tail))).toNat =
      (UInt64.ofNat (b.toNat + 256 * VM.littleEndian tail)).toNat
    simp [addByte, UInt64.toNat_add, UInt64.toNat_mul, Nat.mul_mod, Nat.add_mod]

private theorem digits_lt (bs : Bytes) : VM.littleEndian bs < 256^bs.length := by
  induction bs with
  | nil => decide
  | cons b tail ih =>
    have hb := b.toNat_lt
    change b.toNat + 256 * VM.littleEndian tail < 256^(tail.length + 1)
    rw [Nat.pow_succ]
    omega

def parseCompact (tag : UInt8) (tail : Bytes) : Option (Nat × Bytes) := do
  let width := (fieldWidth tag).toNat
  guard (width ≤ tail.length)
  let value := if width = 0 then tag.toUInt64 else (tail.take width).foldr addByte 0
  guard (canonical tag value)
  return (value.toNat, tail.drop width)

theorem compact_eq (tag : UInt8) (tail : Bytes) :
    VM.readCompact (tag :: tail) = parseCompact tag tail := by
  have bound (n : Nat) (h : n ≤ 8) : VM.littleEndian (tail.take n) < 2^64 :=
    Nat.lt_of_lt_of_le (digits_lt _) (Nat.pow_le_pow_right (by decide)
      (by simp; omega : (tail.take n).length ≤ 8))
  have val (n : Nat) (h : n ≤ 8) : ((tail.take n).foldr addByte 0).toNat = VM.littleEndian (tail.take n) := by
    rw [digits_eq, UInt64.toNat_ofNat_of_lt' (bound n h)]
  have fitsWidth (n : Nat) : min tail.length n = n ↔ n ≤ tail.length := by omega
  by_cases tiny : tag < 253
  · simp [VM.readCompact, parseCompact, tiny, fieldWidth, canonical, guard]
  · by_cases two : tag = 253 <;> by_cases four : tag = 254 <;>
      simp [VM.readCompact, parseCompact, tiny, two, four, fieldWidth, canonical, guard,
        failure, Alternative.failure, UInt64.le_iff_toNat_le, val, Nat.min_comm, fitsWidth]

/-- Canonical decoding makes the width computed from the value equal the
number of bytes consumed at this cursor, including the tag. -/
theorem prefix_width (tag : UInt8) (tail rest : Bytes) (n : Nat)
    (parsed : VM.readCompact (tag :: tail) = some (n,rest)) :
    compactWidth n = 1 + (fieldWidth tag).toNat ∧ rest = tail.drop (fieldWidth tag).toNat := by
  have upper (width : Nat) : VM.littleEndian (tail.take width) < 256^width :=
    Nat.lt_of_lt_of_le (digits_lt _) (Nat.pow_le_pow_right (by decide) (by simp; omega))
  by_cases small : tag < 253
  · simp [VM.readCompact, small] at parsed
    obtain ⟨rfl,rfl⟩ := parsed
    have lt : tag.toNat < 253 := UInt8.lt_iff_toNat_lt.mp small
    simp [compactWidth, fieldWidth, small, lt]
  · by_cases two : tag = 253 <;> by_cases four : tag = 254 <;>
      simp [VM.readCompact, fieldWidth, two, four, small, guard, failure, Alternative.failure] at parsed ⊢
    all_goals split at parsed <;> simp_all
    all_goals split at parsed <;> simp_all
    all_goals obtain ⟨rfl,rfl⟩ := parsed
    all_goals simp [compactWidth, upper]
    all_goals (repeat' split) <;> omega

end RegScript.Wire.CPolicyFrame
