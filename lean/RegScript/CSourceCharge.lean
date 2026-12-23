import RegScript.CSource.Clang.Declarations
import RegScript.CSourceFrontend
import RegScript.CSource.Charge.RoundTrip
import RegScript.CControl

namespace RegScript.CSource.Charge
open VM RestrictedC

def importedUnits := cTree! "verify.c" "units" []
def importedDebit := cTree! "verify.c" "debit" []
def importedChargeRepeat := cTree! "verify.c" "charge_repeat" []

theorem units_source : importedUnits = unitsTree unitsProgram := rfl

theorem debit_source : ∃ sameType, importedDebit = debitTree debitProgram sameType := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

theorem charge_repeat_source : importedChargeRepeat = chargeRepeatTree repeatProgram := rfl

/-- Require one consistent cast convention for the whole declaration. -/
private def readDebit (t : Tree) := Decode.debit false t <|> Decode.debit true t

theorem recovered_units : Decode.units importedUnits = some unitsProgram := by
  rw [units_source]
  exact Decode.units_round_trip _ ⟨⟨⟨trivial,trivial⟩,rfl⟩,trivial⟩

theorem recovered_debit : readDebit importedDebit = some debitProgram := by
  obtain ⟨sameType,source⟩ := debit_source
  rw [source,readDebit]
  cases sameType with
  | false => rw [Decode.debit_round_trip]; rfl
  | true =>
    have mismatch : Decode.debit false (debitTree debitProgram true) = none := by rfl
    rw [mismatch,Decode.debit_round_trip]
    rfl

theorem recovered_repeat : Decode.chargeRepeat importedChargeRepeat = some repeatProgram := by
  rw [charge_repeat_source]
  exact Decode.repeat_round_trip _ ⟨trivial,rfl⟩

def sizeCode := (Decode.units importedUnits).get (by rw [recovered_units]; rfl)
private def debitCode := (readDebit importedDebit).get (by rw [recovered_debit]; rfl)
private def repeatCode := (Decode.chargeRepeat importedChargeRepeat).get (by rw [recovered_repeat]; rfl)

theorem size_code : sizeCode = unitsProgram :=
  Option.some.inj ((Option.some_get _).trans recovered_units)
private theorem debit_code : debitCode = debitProgram :=
  Option.some.inj ((Option.some_get _).trans recovered_debit)
private theorem repeat_code : repeatCode = repeatProgram :=
  Option.some.inj ((Option.some_get _).trans recovered_repeat)

inductive SizeABI where | word32 | word64

def SizeABI.bits : SizeABI → Nat
  | .word32 => 32 | .word64 => 64

def spanUnits (abi : SizeABI) (length width : Nat) : Nat :=
  sizeCode.evalWord abi.bits length width

/-- C adds the width before subtracting one. Bound that intermediate
even if the rounded quotient alone would fit. -/
theorem spanUnits_exact (abi : SizeABI) (n w : Nat) (positive : 0 < w) (bound : n + w < 2^32) :
    spanUnits abi n w = sizeCode.eval n w := by
  rw [spanUnits,size_code]
  have fits : 2^32 ≤ 2^abi.bits := by cases abi <;> decide
  let bytes := BitVec.ofNat abi.bits n
  let width := BitVec.ofNat abi.bits w
  let one := BitVec.ofNat abi.bits 1
  have bytesNat : bytes.toNat = n := Nat.mod_eq_of_lt (by omega)
  have widthNat : width.toNat = w := Nat.mod_eq_of_lt (by omega)
  have oneNat : one.toNat = 1 := Nat.mod_eq_of_lt (by omega)
  have sum : (bytes + width).toNat = n + w := by
    rw [BitVec.toNat_add, bytesNat, widthNat, Nat.mod_eq_of_lt (by omega)]
  have oneFits : one ≤ bytes + width := by
    rw [BitVec.le_def, oneNat, sum]
    omega
  change ((bytes + width - one) / width).toNat = (n + w - 1) / w
  rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le oneFits, sum, oneNat, widthNat]

theorem spanUnits_eq_bounded (abi : SizeABI) (n : Nat) (bound : n ≤ 4000000) :
    spanUnits abi n 8 = VM.units n := by
  rw [spanUnits_exact abi n 8 (by decide) (by omega),size_code,units_eval]
  unfold VM.units
  omega

theorem spanUnits_eq (abi : SizeABI) (n : Nat) (bound : n ≤ 520) :
    spanUnits abi n 8 = VM.units n :=
  spanUnits_eq_bounded abi n (by omega)

/-- The typed subobject addresses used by debit are ordinary uint32_t
members of a machine's result struct. The embedding trusts the C11 types
provided by stdint.h. -/
theorem machine_type : cStruct! "verify.c" "Machine" =
    [("w", "RsWorkspace *"), ("v", "const RsVerifier *"), ("result", "RsResult"),
     ("stream", "Reader"), ("main_count", "uint16_t"), ("alt_count", "uint16_t"),
     ("used", "uint16_t"), ("free_head", "uint16_t"), ("ordinal", "uint8_t"),
     ("in_loop", "_Bool"), ("program_start", "const uint8_t *"), ("program_length", "size_t"),
     ("cached_position", "uint32_t"), ("cached_flags", "uint8_t"),
     ("digests", "uint8_t[7][32]"), ("curve", "RsCurve"), ("deques", "Deques *")] := rfl

theorem result_type : cStruct! "verify.c" "RsResult" =
    [("spent", "uint32_t"), ("remaining", "uint32_t"), ("dispatches", "uint32_t"),
     ("hash_calls", "uint32_t"), ("hash_blocks", "uint32_t")] := rfl

/-- The only C stores here are the two uint32_t fields of one valid machine. -/
def debit (amount : Nat) (w : Work) := runDebit amount debitCode w

theorem debit_eq (amount : Nat) (w : Work) :
    debit amount w =
      (if amount > w.remaining.toNat then some (false, w)
       else some (true, ⟨w.spent + amount.toUInt32, w.remaining - amount.toUInt32⟩)) := by
  by_cases enough : amount > w.remaining.toNat <;>
    simp [debit, debit_code, debitProgram, runDebit, ChargeField.get, ChargeField.set, enough]

/-- On a funded input both C counters represent the exact natural-number update. -/
theorem debit_accounting (w : Work) (amount : Nat)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) (funded : amount ≤ w.remaining.toNat) :
    ∃ next, debit amount w = some (true, next) ∧
      next.spent.toNat = w.spent.toNat + amount ∧
      next.remaining.toNat = w.remaining.toNat - amount := by
  have fits : amount < 2^32 := by have := w.remaining.toNat_lt; omega
  have value : amount.toUInt32.toNat = amount := UInt32.toNat_ofNat_of_lt' fits
  have le : amount.toUInt32 ≤ w.remaining := by simpa [UInt32.le_iff_toNat_le, value] using funded
  rw [debit_eq, if_neg (Nat.not_lt_of_ge funded)]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [UInt32.toNat_add, value]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [UInt32.toNat_sub_of_le _ _ le, value]

def chargeRepeat (abi : SizeABI) (length : UInt8) (w : Work) : Option (Bool × Work) :=
  repeatCode.eval (length != 0) (fun width => debit (spanUnits abi length.toNat width)) w

private theorem repeat_guard (abi : SizeABI) (length : UInt8) (w : Work) :
    chargeRepeat abi length w =
      (if length == 0 then some (false, w) else debit (spanUnits abi length.toNat 8) w) := by
  by_cases zero : length = 0 <;>
    simp [chargeRepeat, repeat_code, repeatProgram, RepeatTest.eval, zero]

/-- The release executor discards the machine on a rejected charge. -/
def accepted : Option (Bool × σ) → Option σ
  | some (true, next) => some next
  | _ => none

def repeatDebit (pay : Nat → σ → Option σ) (length : Nat) (s : σ) : Option σ :=
  accepted (repeatCode.eval (length != 0)
    (fun width x => (pay (sizeCode.eval length width) x).map (true, ·)) s)

theorem repeatDebit_eq (pay : Nat → σ → Option σ) (length : Nat) (s : σ) :
    repeatDebit pay length s = if length = 0 then none else pay (VM.units length) s := by
  have units : unitsProgram.eval length 8 = VM.units length := by
    simp only [units_eval,VM.units]
    rw [show length + 8 - 1 = length + 7 by omega]
  by_cases z : length = 0
  · simp [repeatDebit,repeat_code,repeatProgram,RepeatTest.eval,z,accepted]
  · simp only [repeatDebit,repeat_code,repeatProgram,RepeatTest.eval,size_code,units,
      bind,Option.bind_some,if_neg z]
    simp only [bne_iff_ne, z, ne_eq, not_false_eq_true, ↓reduceIte]
    cases pay (VM.units length) s <;> rfl

theorem repeatDebit_work (abi : SizeABI) (length : UInt8) (w : Work) :
    repeatDebit (fun n t => accepted (debit n t)) length.toNat w =
      accepted (chargeRepeat abi length w) := by
  rw [repeatDebit_eq,repeat_guard,spanUnits_eq abi _ (by have := length.toNat_lt; omega)]
  by_cases z : length = 0
  · subst length; rfl
  · have nz : length.toNat ≠ 0 := fun eq => z (UInt8.toNat_inj.mp eq)
    simp [z,nz]

/-- Every count and length on both size_t widths has the reference cost.
A failed guard or debit leaves both counters untouched. -/
theorem repeat_eq (abi : SizeABI) (length : UInt8) (w : Work) :
    chargeRepeat abi length w =
      let cost := (CControl.repeatCharge length).toNat
      if cost = 65535 ∨ w.remaining.toNat < cost then some (false, w)
      else some (true, ⟨w.spent + cost.toUInt32, w.remaining - cost.toUInt32⟩) := by
  rw [CControl.charge_correct]
  rw [repeat_guard, spanUnits_eq abi _ (by have := length.toNat_lt; omega), debit_eq]
  have len := length.toNat_lt
  by_cases good : 0 < length.toNat
  · have small : VM.units length.toNat ≠ 65535 := by simp only [VM.units]; omega
    have z : length ≠ 0 := by intro eq; simp [eq] at good
    simp [good, z, small]
  · have h : length = 0 := UInt8.toNat_inj.mp (by change length.toNat = 0; omega)
    simp [h]

end RegScript.CSource.Charge
