import RegScript.CSourceFrontend

namespace RegScript.CSource.LZ4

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

end RegScript.CSource.LZ4
