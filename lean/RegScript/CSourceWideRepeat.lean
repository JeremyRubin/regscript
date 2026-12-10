import RegScript.CSourceFrontend
import RegScript.CControl
import RegScript.NativeLayoutBounds

namespace RegScript.CSource.WideRepeat

open Lean Elab Term

elab "wideRepeatSource!" name:str : term => do
  return Lean.mkStrLit (← clangDefinition name.getString (← Lean.getFileName) "widerepeat.h")

private def lengthSource := wideRepeatSource! "rs_widerepeat_length"
private def fitsSource := wideRepeatSource! "rs_widerepeat_fits"
private def readSource := wideRepeatSource! "rs_read_widerepeat"

def wireLength (low middle high : UInt8) : Nat :=
  low.toNat + 256 * middle.toNat + 65536 * high.toNat

def cLength (low middle high : UInt8) : UInt32 :=
  low.toUInt32 + 256 * middle.toUInt32 + 65536 * high.toUInt32

def cFits (length : UInt32) (remaining : UInt64) : Bool :=
  decide (256 ≤ length ∧ length.toUInt64 ≤ remaining)

set_option maxRecDepth 20000 in
theorem source_pinned :
    lengthSource = "static inline uint32_t rs_widerepeat_length(uint8_t low, uint8_t middle, uint8_t high) {\n    return (uint32_t)low + 256U * (uint32_t)middle + 65536U * (uint32_t)high;\n}" ∧
    fitsSource = "static inline _Bool rs_widerepeat_fits(uint32_t length, uint64_t remaining) {\n    return length >= 256U && length <= remaining;\n}" ∧
    readSource = "static inline _Bool rs_read_widerepeat(Reader *reader, uint32_t *length) {\n    RsSpan bytes;\n    if (!rs_take(reader, 3, &bytes))\n        return 0;\n    *length = rs_widerepeat_length(bytes.data[0], bytes.data[1], bytes.data[2]);\n    return rs_widerepeat_fits(*length, reader->bytes.len - reader->pos);\n}" := by
  decide +kernel

theorem wireLength_lt (low middle high : UInt8) : wireLength low middle high < 2^24 := by
  have := low.toNat_lt
  have := middle.toNat_lt
  have := high.toNat_lt
  unfold wireLength
  omega

theorem cLength_refines (low middle high : UInt8) :
    (cLength low middle high).toNat = wireLength low middle high := by
  have l := low.toNat_lt
  have m := middle.toNat_lt
  have h := high.toNat_lt
  simp only [cLength, wireLength, UInt32.toNat_add, UInt32.toNat_mul,
    UInt8.toNat_toUInt32, UInt32.reduceToNat]
  repeat first | rw [Nat.mod_eq_of_lt (by omega)]

theorem encode_decode (length : Nat) (bound : length < 2^24) :
    (cLength length.toUInt8 (length / 256).toUInt8 (length / 65536).toUInt8).toNat = length := by
  rw [cLength_refines]
  simp only [wireLength, UInt8.toNat_ofNat']
  omega

/-- After taking the three length bytes, C admits exactly a wide body
that fits the current reader. Its end and saved length fit in uint32_t. -/
theorem admits (low middle high : UInt8) (start limit : UInt64) (ordered : start ≤ limit)
    (cap : limit.toNat ≤ 4000000) :
    cFits (cLength low middle high) (limit - start) = true ↔
      let length := wireLength low middle high
      256 ≤ length ∧ start.toNat + length ≤ limit.toNat ∧
        start.toNat + length < 2^32 := by
  simp only [cFits, decide_eq_true_eq, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le,
    UInt32.reduceToNat, UInt32.toNat_toUInt64, UInt64.toNat_sub_of_le _ _ ordered, cLength_refines]
  have order := UInt64.le_iff_toNat_le.mp ordered
  omega

open VM in
theorem execution (ctx : VM.Context) (frame : ExecFrame) (last : UInt8)
    (length : Nat) (body : List Wire.Instr) (s : Machine) (wide : 256 ≤ length) :
    execInstr ctx frame (.loop last length body) s = (do
      let dispatched ← s.debit 1
      let paid ← dispatched.debit (units length)
      repeatBody (fun i => execCode ctx (frame.enter i) body) (last.toNat + 1) paid) := by
  have nonempty : 0 < length := by omega
  simp [execInstr, guard, nonempty]

/-- The layout pass uses the same multiplication for narrow and wide bodies. -/
theorem layout_close (start body : UInt64) (last : UInt8)
    (prefixBound : start.toNat ≤ 4000000 * 256^4)
    (bodyBound : body.toNat ≤ 4000000 * 256^3) :
    (Native.addLayoutCopies start body (last.toUInt16 + 1)).toNat =
      start.toNat + body.toNat * (last.toNat + 1) := by
  have ordinalBound := last.toNat_lt
  have visits : (last.toUInt16 + 1).toNat = last.toNat + 1 := by
    simp [UInt16.toNat_add, Nat.mod_eq_of_lt (show last.toNat + 1 < 2^16 by omega)]
  rw [Native.addLayoutCopies_exact start body _ prefixBound bodyBound (by omega), visits]

end RegScript.CSource.WideRepeat
