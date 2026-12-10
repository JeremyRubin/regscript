import RegScript.CSourceFrontend
import RegScript.LZ4Block

namespace RegScript.CSource.LZ4

open LZ4Block (Bytes)

/-- The control phases stored by the native incremental decoder. -/
inductive Phase where
  | token | literal | match | done | bad
  deriving DecidableEq, Repr

/-- C-width state after `rs_lz4_begin`; pointer validity is carried by the
refinement relation rather than represented as an address in the model. -/
structure State where
  capacity : UInt32
  size : UInt32
  sequenceLimit : UInt32
  phase : Phase
  deriving DecidableEq, Repr

structure BeginArgs where
  decoderPresent : Bool
  inputPresent : Bool
  inputLength : Nat
  historyPresent : Bool
  capacity : UInt32
  size : UInt32
  sequenceLimit : UInt32

private def renderBegin := r#"_Bool rs_lz4_begin(RsLz4Decoder *d, RsSpan input, uint32_t size, uint8_t *history, uint32_t capacity, uint32_t sequence_limit) {
    if (!d)
        return 0;
    *d = (RsLz4Decoder){.phase = RS_LZ4_BAD};
    if (!input.data || !input.len || !history || capacity < RS_LZ4_WINDOW || (capacity & (capacity - 1)) || size > RS_LZ4_PROGRAM_LIMIT)
        return 0;
    *d = (RsLz4Decoder){.input = input, .history = history, .capacity = capacity, .size = size, .sequence_limit = sequence_limit, .phase = RS_LZ4_TOKEN};
    return 1;
}"#

/-- Pin the refinement proof to the definition in the compiled codec. -/
def beginSource : String := cLZ4Function! "rs_lz4_begin"
def pullSource : String := cLZ4Function! "rs_lz4_pull"

theorem begin_source_eq : beginSource = renderBegin := by decide +kernel
theorem pull_source_present : pullSource.length > 0 := by native_decide

private def powerOfTwoCapacity (capacity : UInt32) : Bool :=
  capacity &&& (capacity - 1) == 0

/-- Operational meaning of the imported initialization body. A present
decoder is left in the sticky bad phase on every rejected argument set. -/
def begin (a : BeginArgs) : Bool × Option State :=
  if !a.decoderPresent then (false, none)
  else if !a.inputPresent || a.inputLength = 0 || !a.historyPresent ||
      a.capacity < 16384 || !powerOfTwoCapacity a.capacity || a.size > 4000000 then
    (false, some ⟨0, 0, 0, .bad⟩)
  else
    (true, some ⟨a.capacity, a.size, a.sequenceLimit, .token⟩)

theorem begin_success_iff (a : BeginArgs) :
    (begin a).1 = true ↔
      a.decoderPresent = true ∧ a.inputPresent = true ∧ a.inputLength ≠ 0 ∧
      a.historyPresent = true ∧ ¬ a.capacity < 16384 ∧
      powerOfTwoCapacity a.capacity = true ∧ ¬ a.size > 4000000 := by
  cases hd : a.decoderPresent <;> cases hi : a.inputPresent <;>
    cases hh : a.historyPresent <;> cases hp : powerOfTwoCapacity a.capacity <;>
    by_cases hl : a.inputLength = 0 <;> by_cases hc : a.capacity < 16384 <;>
    by_cases hs : a.size > 4000000 <;>
    simp [begin, hd, hi, hh, hp, hl, hc, hs]

theorem begin_success_bounds (a : BeginArgs) (ok : (begin a).1 = true) :
    16384 ≤ a.capacity.toNat ∧ a.size.toNat ≤ 4000000 := by
  obtain ⟨_, _, _, _, capacity, _, size⟩ := (begin_success_iff a).mp ok
  simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat] at capacity size
  omega

theorem begin_success_state (a : BeginArgs) (ok : (begin a).1 = true) :
    (begin a).2 = some ⟨a.capacity, a.size, a.sequenceLimit, .token⟩ := by
  obtain ⟨hd, hi, hl, hh, hc, hp, hs⟩ := (begin_success_iff a).mp ok
  simp [begin, hd, hi, hl, hh, hc, hp, hs]

theorem decode_length_source :
    cLZ4Function! "decode_length" = r#"static _Bool decode_length(RsLz4Decoder *d, uint32_t code, uint32_t base, uint32_t room, uint32_t *length) {
    uint32_t len = code + base;
    if (len > room)
        return 0;
    if (code == 15) {
        uint8_t byte;
        do {
            if (d->cursor == d->input.len)
                return 0;
            byte = d->input.data[d->cursor++];
            len = regscript_lz4_extend(len, byte, room);
            if (len == 4294967295U)
                return 0;
        } while (byte == 255);
    }
    *length = len;
    return 1;
}"# := by decide +kernel

/-- The input argument is the suffix at the C cursor. The reload guard
checks for an empty suffix before reading or advancing the cursor. -/
def extendLength (room len : UInt32) : Bytes → Option (UInt32 × Bytes)
  | [] => none
  | byte :: rest =>
    let next := LZ4Window.extend len byte room
    if next = 0xffffffff then none
    else if byte = 255 then extendLength room next rest else some (next, rest)

def decodeLength (code base room : UInt32) (suffix : Bytes) : Option (UInt32 × Bytes) :=
  let len := code + base
  if len > room then none
  else if code = 15 then extendLength room len suffix else some (len, suffix)

private def lengthView (result : Option (UInt32 × Bytes)) : Option (Nat × Bytes) :=
  result.map fun (len, suffix) => (len.toNat, suffix)

private theorem extendLength_eq (room len : UInt32) (suffix : Bytes)
    (bound : room.toNat ≤ 4000000) :
    lengthView (extendLength room len suffix) = LZ4Block.readExtra room.toNat len.toNat suffix := by
  induction suffix generalizing len with
  | nil => rfl
  | cons byte rest ih =>
    have exactLen := LZ4Window.extend_exact len byte room
    have continuation : byte = 255 ↔ byte.toNat = 255 := by
      rw [← UInt8.toNat_inj]
      rfl
    by_cases fits : len.toNat + byte.toNat ≤ room.toNat
    · rw [if_pos fits] at exactLen
      have live : LZ4Window.extend len byte room ≠ 0xffffffff := by
        intro sentinel
        rw [sentinel] at exactLen
        change 4294967295 = _ at exactLen
        omega
      by_cases more : byte.toNat = 255
      · have h : ¬room.toNat < len.toNat + 255 := by omega
        simp [extendLength, live, continuation, more, ih, exactLen, LZ4Block.readExtra, h]
      · simp [extendLength, live, continuation, more, lengthView, exactLen, LZ4Block.readExtra,
          Nat.not_lt.mpr fits]
    · rw [if_neg fits] at exactLen
      have stop : LZ4Window.extend len byte room = 0xffffffff := UInt32.toNat_inj.mp exactLen
      simp [extendLength, stop, lengthView, LZ4Block.readExtra, Nat.lt_of_not_ge fits]

/-- Both native call sites use a four-bit code and base zero or four.
Every byte string, including truncated continuations, agrees with the
reference parser. -/
theorem decodeLength_eq (code base room : UInt32) (suffix : Bytes)
    (bound : room.toNat ≤ 4000000) (small : code.toNat + base.toNat < 2^32) :
    lengthView (decodeLength code base room suffix) =
      LZ4Block.readLength code.toNat base.toNat room.toNat suffix := by
  have sum : (code + base).toNat = code.toNat + base.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt small]
  have extended : code = 15 ↔ code.toNat = 15 := by
    rw [← UInt32.toNat_inj]
    rfl
  simp only [decodeLength, LZ4Block.readLength, UInt32.lt_iff_toNat_lt, sum, extended]
  split
  · rfl
  · split
    · rw [extendLength_eq room (code + base) suffix bound, sum]
    · simp [lengthView, sum]

end RegScript.CSource.LZ4
