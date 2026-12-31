import RegScript.CSource.Policy.Arithmetic
import RegScript.CSourceCharge
import RegScript.ReleasePacking
import RegScript.CSourceMemoryServices

namespace RegScript.CSource.ReleaseBoundary
open VM ReleaseWords

open WordBoundary (layout parameters)

private def compactBytes (x : UInt64) : Bytes :=
  if x.toNat < layout.compactTag then [x.toUInt8]
  else
    let size := if x.toNat ≤ layout.shortLimit then 3 else if x.toNat ≤ layout.wideLimit then 5 else 9
    let tag := if size = 3 then layout.compactTag else if size = 5 then 254 else 255
    tag.toUInt8 :: WordBytes.write (size-1) true x

private theorem compact_eq (x : UInt64) : compactBytes x = compact x := by
  simp only [compactBytes, compact, parameters, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  change (if x.toNat < 253 then _ else _) = (if x.toNat < 253 then _ else _)
  by_cases a : x.toNat < 253
  · simp [a]
  by_cases b : x.toNat ≤ 65535 <;> by_cases c : x.toNat ≤ 4294967295 <;>
    simp [a, b, c, WordBytes.write_eq, word]

/-- The array belongs to word_boundary. The signed encoder sees
only a pointer, so connect both its write requirement and the number
of bytes compared after decoding to the caller's storage. -/
theorem signed_buffer (x : UInt64) :
    PolicyExec.Word.capacity ≤ layout.capacity ∧
    ∃ out, PolicyExec.Word.encode x = some out ∧ out.length ≤ layout.capacity := by
  rw [parameters]
  exact ⟨Nat.le_refl _, _, PolicyExec.Word.encode_eq x, ReleasePacking.signed_size x⟩

theorem compact_buffer (x : UInt64) : (compactBytes x).length ≤ layout.capacity := by
  rw [compact_eq,parameters]
  simp only [compact]
  split
  · simp
  · split
    · simp
    · split <;> simp [word]

private def convert (e : Effects σ) (unpacking : Bool) (dst : Nat) (input : Bytes) (f : UInt8) : Step σ Unit := do
  if unpacking then
    let x ← liftM (ReleasePacking.unpackValue f input)
    e.debit (1 + if input.length > layout.width then 1 else 0)
    ReleaseArithmetic.put e dst x
  else
    guard (input.length = layout.width)
    let bs ← liftM (ReleasePacking.packValue f (WordBytes.read input true))
    e.debit (1 + if bs.length > layout.width then 1 else 0)
    e.write dst bs

private theorem unpack_eq (e : Effects σ) (dst : Nat) (input : Bytes) (f : UInt8) :
    convert e true dst input f = (do
      let x ← liftM (unpack f input)
      e.debit (units (max 8 input.length))
      e.write dst (word x.toNat)) := by
  simp only [convert, ↓reduceIte, ← ReleasePacking.unpackValue_eq, ReleaseArithmetic.put_eq]
  cases h : ReleasePacking.unpackValue f input with
  | none => rfl
  | some x =>
    rw [← ReleasePacking.cost _ (ReleasePacking.unpack_size h)]
    rfl

private theorem pack_eq (e : Effects σ) (dst : Nat) (input : Bytes) (f : UInt8) :
    convert e false dst input f = (do
      guard (input.length = 8)
      let bs ← liftM (pack f (unsigned input.reverse).toUInt64)
      e.debit (units (max 8 bs.length))
      e.write dst bs) := by
  simp only [convert, Bool.false_eq_true, ↓reduceIte, WordBytes.read_eq, ← ReleasePacking.packValue_eq]
  cases h : ReleasePacking.packValue f (unsigned input.reverse).toUInt64 with
  | none => rfl
  | some bs =>
    have cost := ReleasePacking.cost _ (ReleasePacking.pack_size h)
    have liftSome : (liftM (some bs) : Step σ Bytes) = pure bs := rfl
    simp only [liftSome, pure_bind, parameters]
    rw [← cost]

inductive Op where
  | load32 | loadCompact | packCompact | unpack | pack

def Op.code : Op → UInt8
  | .load32 => (cEnumValue! "P_LOAD32" : Nat).toUInt8
  | .loadCompact => (cEnumValue! "P_LOADCOMPACT" : Nat).toUInt8
  | .packCompact => (cEnumValue! "P_PACKCOMPACT" : Nat).toUInt8
  | .unpack => (cEnumValue! "P_UNPACK" : Nat).toUInt8
  | .pack => (cEnumValue! "P_PACK" : Nat).toUInt8

/-- Called only for the five kinds that dispatch to word_boundary. The
compact reader, readers of operands, debit and destination are stateful. -/
def execute (e : Effects σ) (op : Op) (dst : Nat) : Step σ Unit := do
  match op with
  | .load32 =>
    e.debit 1
    let input ← e.takeStream layout.narrow
    ReleaseArithmetic.put e dst (WordBytes.read input true)
  | .loadCompact =>
    let value ← e.compactStream
    e.debit (1 + if value.toNat > layout.wideLimit then 1 else 0)
    ReleaseArithmetic.put e dst value
  | .packCompact =>
    let input ← MemoryServices.operand e
    guard (input.length = layout.width)
    let bytes := compactBytes (WordBytes.read input true)
    e.debit (Charge.spanUnits .word64 bytes.length layout.width)
    e.write dst bytes
  | .unpack | .pack =>
    let input ← MemoryServices.operand e
    let format ← e.codeByte
    convert e (match op with | .unpack => true | _ => false) dst input format

theorem execute_eq (e : Effects σ) (op : Op) (dst : Nat) :
    execute e op dst = boundary e op.code dst := by
  cases op with
  | load32 =>
    have wrap (n : Nat) : word (n % 18446744073709551616) = word n := ReleaseArithmetic.word_mod n
    simp [execute, Op.code, boundary, parameters, ReleaseArithmetic.put_eq, WordBytes.read_eq, wrap]
  | loadCompact =>
    have cost (x : UInt64) : 1 + (if x.toNat > 4294967295 then 1 else 0) = (if x ≤ 4294967295 then 1 else 2) := by
      simp only [UInt64.le_iff_toNat_le]
      change _ = (if x.toNat ≤ 4294967295 then 1 else 2)
      split <;> split <;> omega
    simp [execute, Op.code, boundary, parameters, cost, ReleaseArithmetic.put_eq]
  | packCompact =>
    have cost (x : UInt64) :
        Charge.spanUnits .word64 (compactBytes x).length layout.width = units (compactBytes x).length := by
      have bound := compact_buffer x
      rw [parameters] at bound ⊢
      exact Charge.spanUnits_eq _ _ (Nat.le_trans bound (by decide))
    simp only [execute, cost]
    simp [MemoryServices.operand_eq, Op.code, boundary, parameters, compact_eq, WordBytes.read_eq]
  | unpack => simp [execute, MemoryServices.operand_eq, Op.code, boundary, unpack_eq]
  | pack => simp [execute, MemoryServices.operand_eq, Op.code, boundary, pack_eq]

end RegScript.CSource.ReleaseBoundary
