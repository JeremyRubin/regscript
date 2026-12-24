import RegScript.CSourceDeclaredBankOps
import RegScript.CSourceReleaseReaders

namespace RegScript.CSource.DeclaredBankOps
open ReleaseControl
open RestrictedC (BankOpProgram bankOpProgram BankTag)

/-- The unsigned opcode expression in rs_deque_op, before switching on
the local enum. The header admits a contiguous interval of kinds. -/
def opcode32 (kind : UInt32) : UInt32 :=
  if kind < program.extended.toUInt32 then (kind - program.ordinal.toUInt32) >>> program.shift.toUInt32
  else kind - program.extended.toUInt32

theorem opcode_exact (kind : UInt32) (low : 64 ≤ kind.toNat) :
    (opcode32 kind).toNat = program.opcode kind.toNat := by
  rw [opcode32, program_eq]
  change (if kind < 160 then (kind - 64) >>> 4 else kind - 160).toNat =
    (if kind.toNat < 160 then (kind.toNat - 64) >>> 4 else kind.toNat - 160)
  have threshold : kind < 160 ↔ kind.toNat < 160 := UInt32.lt_iff_toNat_lt
  by_cases short : kind < 160
  · have start : (64 : UInt32) ≤ kind := UInt32.le_iff_toNat_le.mpr low
    rw [if_pos short, if_pos (threshold.mp short), UInt32.toNat_shiftRight,
      UInt32.toNat_sub_of_le _ _ start]
    rfl
  · have below : (160 : UInt32) ≤ kind := UInt32.le_iff_toNat_le.mpr (Nat.le_of_not_gt (mt threshold.mpr short))
    rw [if_neg short, if_neg (mt threshold.mpr short), UInt32.toNat_sub_of_le _ _ below]
    rfl

private def needsAge : Option BankTag → Bool
  | some .read | some .bwrite => true
  | _ => false

private theorem tag_test (i : Nat) :
    needsAge bankOpProgram.tags[i]? = (i == 0 || i == 6) := by
  iterate 8 (cases i <;> first | rfl | rename_i i)

theorem age_kinds (kind : Nat) (low : 64 ≤ kind) (high : kind ≤ 166) :
    needsAge program.tags[program.opcode kind]? =
      (kind / 16 = 4 || (kind = 0xa0 || kind = 166)) := by
  rw [program_eq, tag_test]
  apply Bool.eq_iff_iff.mpr
  simp only [BankOpProgram.opcode, bankOpProgram, Nat.shiftRight_eq_div_pow,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split <;> omega

/-- Project the bytes requested by the execution switch. The machine
can stop sooner on an invalid bank, a bad register, or an unpaid debit. -/
def executionOperands (bindings : Bytes) (dst kind : Nat) (wire : Bytes) : Option Frame := do
  guard (dst < 15)
  let (id,tail) ← address kind wire
  if needsAge program.tags[(opcode32 kind.toUInt32).toNat]? then
    let (age,rest) ← ReleaseReaders.byte tail
    if program.doubleEnd ≤ age.toNat ∧ age.toNat ≤ program.doubleEnd + 7 then
      let (upper,rest) ← ReleaseReaders.byte rest
      return .special (.bank dst kind id (some (.indexed age upper.toNat))) rest
    if age = 0xf8 then
      let (selector,rest) ← Reader.field Reader.word? rest
      let (argument,rest) ← Reader.field Reader.word? rest
      guard (selector ≠ 0 ∧ bindings[(selector-1)/2]? = some id.toUInt8)
      return .special (.bank dst kind id (some (.cursor selector argument))) rest
    if age.toNat = program.escaped then
      let (n,rest) ← Reader.field Reader.word? rest
      return .special (.bank dst kind id (some (.indexed age n))) rest
    return .special (.bank dst kind id (some (.indexed age 0))) rest
  return .special (.bank dst kind id none) tail

theorem executionOperands_eq {bindings : Bytes} (dst kind : Nat) (wire : Bytes) (low : 64 ≤ kind) (high : kind ≤ 166) :
    executionOperands bindings dst kind wire = bankFrame bindings dst kind wire := by
  unfold executionOperands bankFrame
  have width : kind.toUInt32.toNat = kind := by
    exact UInt32.toNat_ofNat_of_lt' (by change kind < 2^32; omega)
  rw [address_eq,opcode_exact _ (by rwa [width]),width]
  congr 1
  funext _
  have esc (a : UInt8) : a.toNat = program.escaped ↔ a = 0xff := by
    rw [program_eq]
    change a.toNat = (255 : UInt8).toNat ↔ a = 255
    rw [UInt8.toNat_inj]
  have upper : program.doubleEnd = 240 := by rw [program_eq]; rfl
  simp only [bankBody,upper,age_kinds kind low high, ReleaseReaders.byte_eq, Reader.field_word, esc]
  by_cases age : (kind / 16 = 4 || (kind = 0xa0 || kind = 166)) = true <;>
    by_cases ext : kind ≥ 160 <;> simp only [age,ext,↓reduceIte] <;> cases wire with
    | nil => rfl
    | cons id tail =>
      cases tail with
      | nil => rfl
      | cons _ rest => cases rest <;> rfl

end RegScript.CSource.DeclaredBankOps
