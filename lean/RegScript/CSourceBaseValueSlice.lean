import RegScript.CSource.Value.Slice
import RegScript.CSourceBaseValueDigits
import RegScript.CValueSlice

namespace RegScript.CSource.BaseValue
open VM MixedExec

def payload (abi : Charge.SizeABI) (data : Bytes) (bytes : Bool) (off bits : Nat)
    (size width : UInt8) :=
  let padding := width.toNat - Charge.spanUnits abi bits 8
  List.replicate padding (0 : UInt8) ++
    if bytes then (data.drop (off/8)).take size.toNat else emit data off bits (width.toNat-padding)

theorem byteUnits (abi : Charge.SizeABI) (size : UInt8) :
    Charge.spanUnits abi (size.toNat * 8) 8 = size.toNat := by
  have eq : ∀ n : Fin 256, Charge.spanUnits .word32 (n.val * 8) 8 = n.val ∧
    Charge.spanUnits .word64 (n.val * 8) 8 = n.val := by decide +kernel
  have both := eq ⟨_,size.toNat_lt⟩
  cases abi <;> first | exact both.1 | exact both.2

theorem payload_eq (abi : Charge.SizeABI) (data : Bytes) (bytes : Bool) (start : Nat)
    (size width : UInt8) :
    let unit := if bytes then 8 else 1
    let bits := size.toNat * unit
    let offset := start * unit
    offset + bits ≤ 8 * data.length → bits ≤ 8*width.toNat →
      payload abi data bytes offset bits size width =
      bigEndian (field (unsigned data) (8*data.length) offset bits) width.toNat := by
  intro unit bits offset fits room
  cases bytes with
  | true =>
    change start*8 + size.toNat*8 ≤ 8*data.length at fits
    change size.toNat*8 ≤ 8*width.toNat at room
    simpa [unit, bits, offset, payload, byteOutput, byteUnits, Nat.mul_comm 8]
      using byteOutput_eq data start size.toNat width.toNat (by omega) (by omega)
  | false =>
    change start*1 + size.toNat*1 ≤ 8*data.length at fits
    change size.toNat*1 ≤ 8*width.toNat at room
    have cap : units size.toNat ≤ width.toNat := by unfold units; omega
    have small := size.toNat_lt
    simpa [unit, bits, offset, payload, bitOutput, Charge.spanUnits_eq abi _ (by omega : size.toNat ≤ 520),
      Nat.sub_sub_self cap] using bitOutput_eq data start size.toNat width.toNat (by omega) (by omega)

private def ordinal (flags : UInt8) (ord : Option UInt8) : Option Nat :=
  if flags.toNat &&& 64 != 0 then ord.map UInt8.toNat else some 0

def slice (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) := do
  let (flags, r) ← Reader.byte? e.program s.code
  let v ← source e s ord (flags &&& ValueSlice.rules.selector)
  let (start, r) ← Reader.byte? e.program r
  let (size, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  guard (width ≠ 0)
  let i ← ordinal flags ord
  let bytes := flags &&& 128 != 0
  let unit := if bytes then 8 else 1
  let offset := (start.toNat + i*size.toNat) * unit
  let bits := size.toNat * unit
  guard (offset + bits ≤ 8*v.length ∧ bits ≤ 8*width.toNat)
  let paid ← pay s (Charge.spanUnits e.abi width.toNat 8)
  put e paid r dst (payload e.abi v bytes offset bits size width)

theorem slice_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header flags start size width : UInt8)
    (family : header.toNat / 16 = 3) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = flags :: start :: size :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (slice e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header [flags,start,size,width] (view e s)) := by
  obtain ⟨rf, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨rs, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨rn, live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨rw', live₄, rest₄⟩ := advance live₃ rest₃
  unfold slice
  simp only [rf, bind, Option.bind_some, show ValueSlice.rules.selector = 63 from rfl, source_eq e s ord _ good]
  cases lookup : (view e s).source (ord.map UInt8.toNat) (flags &&& 63) with
  | none => simp [base, family, lookup]
  | some v =>
    simp only [Option.bind_some, rs, rn, rw']
    have mode : (flags &&& 128 != 0) = decide (flags.toNat ≥ 128) := by
      have table : ∀ i : Fin 256, (i.val.toUInt8 &&& 128 != 0) = decide (i.val ≥ 128) := by decide +kernel
      simpa using table ⟨_, flags.toNat_lt⟩
    unfold ordinal
    cases idx : (if flags.toNat &&& 64 != 0 then ord.map UInt8.toNat else some 0) with
    | none =>
      by_cases flag : flags.toNat &&& 64 = 0
      · simp [flag] at idx
      · cases ord <;> simp [flag] at idx
        by_cases z : width = 0 <;> simp [base, family, flag, z, guard, failure]
    | some i =>
      rw [slice_base _ _ _ _ _ _ _ _ _ _ family lookup idx]
      let bytes := flags &&& 128 != 0
      let unit := if bytes then 8 else 1
      let offset := (start.toNat + i*size.toNat) * unit
      let bits := size.toNat * unit
      have unit_eq : unit = (if flags.toNat ≥ 128 then 8 else 1) := by simp [unit, bytes, mode]
      by_cases z : width = 0
      · simp [guard, z, failure]
      · have yes : (width != 0) = true := bne_iff_ne.mpr z
        simp only [guard, if_pos z, pure, bind, Option.bind_some, yes, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq, ← unit_eq]
        change Option.Rel _
          ((if offset+bits ≤ 8*v.length ∧ bits ≤ 8*width.toNat then some () else none).bind fun _ =>
            (pay s (Charge.spanUnits e.abi width.toNat 8)).bind fun paid =>
              put e paid _ _ (payload e.abi v bytes offset bits size width))
          ((if bits ≤ 8*width.toNat ∧ offset+bits ≤ 8*v.length then some () else none).bind fun _ =>
            ((view e s).debit (units width.toNat)).bind fun paid => paid.write _
              (bigEndian (field (unsigned v) (8*v.length) offset bits) width.toNat))
        by_cases inRange : offset + bits ≤ 8*v.length <;> by_cases room : bits ≤ 8*width.toNat
        all_goals try (solve | simp [room, inRange])
        simp only [room, inRange, and_self, ↓reduceIte, Option.bind_some]
        have wsmall := width.toNat_lt
        rw [Charge.spanUnits_eq _ _ (by omega)]
        rw [payload_eq e.abi v bytes _ _ _ inRange room]
        have payLaw := pay_eq e s (units width.toNat) good small
        cases paid : pay s (units width.toNat) <;> rw [paid] at payLaw
        all_goals
          cases vm : (view e s).debit (units width.toNat) <;> rw [vm] at payLaw
          all_goals cases payLaw
        case none.none.none => exact .none
        case some.some.some next m rel =>
          obtain ⟨_, fresh, rfl⟩ := rel
          exact put_eq e _ _ _ _ fresh live₄ rest₄

end RegScript.CSource.BaseValue
