import RegScript.ZstdNativeDecode
import RegScript.ZstdPhysical
import RegScript.ZstdPlan
import RegScript.ZstdHost

/-! Exported entry points on separate, backed spans. An absent span is
a null pointer. On failure the caller discards partial output, including
any provisional callbacks. On P2 success observe each page before reuse. -/
namespace RegScript.Zstd.Native

open WordEncoding (Byte)
open FourHNative (Memory)

theorem z16_decode_source : z16Function! "z16_decode" =
"_Bool z16_decode(Z16Workspace *work, const uint8_t *body, size_t body_size, uint8_t *output, size_t decoded_size) {
    if (decoded_size > SLOTS * PAGE)
        return 0;
    Output out = {.base = output, .size = (unsigned int)decoded_size};
    return decode(work, (Input){body, body_size}, &out);
}" := rfl

theorem z16_decode_p2_source : z16Function! "z16_decode_p2" =
"_Bool z16_decode_p2(Z16Workspace *work, const uint8_t *body, size_t body_size, uint8_t *slots, size_t decoded_size, Z16Page visit, void *arg) {
    if (decoded_size <= SLOTS * PAGE || decoded_size > MAX_BYTES)
        return 0;
    Output out = {.base = slots, .size = (unsigned int)decoded_size, .visit = visit, .arg = arg};
    return decode(work, (Input){body, body_size}, &out);
}" := rfl

private theorem prefix_caps {bytes h} (ok : readPrefix bytes = some h) :
    bytes.length < maximum ∧ h.size ≤ maximum := by
  simp [readPrefix, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨fits, size, tail, _, ⟨_, cap⟩, _, rest⟩ := ok
  refine ⟨fits, ?_⟩
  by_cases large : slots * page < size
  · simp only [if_pos large] at rest
    split at rest <;> simp [Option.bind_eq_some_iff] at rest <;> grind
  · simp [large, Option.bind_eq_some_iff] at rest
    grind

/-- The largest possible caller budget makes the two host-only checks
vacuous on a valid C prefix. This gives a wire spec for an untagged
body, independently of the actual witness that will later carry it. -/
theorem readPrefix_eq (bytes : List Byte) : readPrefix bytes = admit bytes 4000000 := by
  rw [← admitted_eq]
  unfold admitted
  cases h : readPrefix bytes with
  | none =>
    by_cases fits : bytes.length + 1 ≤ 4000000 ∧ 4000000 ≤ maximum <;>
      simp [guard, fits] <;> rfl
  | some pref =>
    have ⟨len, cap⟩ := prefix_caps h
    have fits : bytes.length + 1 ≤ 4000000 ∧ 4000000 ≤ maximum := by
      unfold maximum at *
      omega
    have big : pref.size ≤ 16 * 4000000 := by unfold maximum at cap; omega
    simp [guard, fits, big]

def sizeABI (input : Option (List Byte)) (hasSize : Bool) : Option Nat := do
  let bytes ← input
  let h ← readPrefix bytes
  guard hasSize
  return h.size

theorem sizeABI_eq (input : Option (List Byte)) (hasSize : Bool) :
    sizeABI input hasSize = (do
      guard hasSize
      return (← admit (← input) 4000000).size) := by
  cases input <;> cases hasSize <;> simp [sizeABI, readPrefix_eq, guard]
  all_goals first | rfl | (rename_i bytes; cases admit bytes 4000000 <;> rfl)

def checked (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    Option (Prefix × Result) := do
  guard (work ∧ output ∧ cap ≠ 0)
  let h ← readPrefix (← input)
  guard (h.size = cap)
  return (h, ← body h)

def specification (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    Option (Prefix × Result) := do
  guard (work ∧ output)
  let h ← admit (← input) 4000000
  let r ← payload wire h
  guard (r.output.size = cap)
  return (h, r)

theorem checked_eq : checked = specification := by
  funext input work output cap
  apply Option.ext
  rintro ⟨p, result⟩
  simp [checked, specification, readPrefix_eq, Option.bind_eq_some_iff, guard]
  constructor
  · rintro ⟨⟨hw, ho, _⟩, bytes, inp, h, ok, len, parsed, rfl⟩
    rw [body_eq ok] at parsed
    have size := (payload_complete ok (by rw [executable_eq]; exact parsed)).1
    exact ⟨⟨hw, ho⟩, bytes, inp, h, ok, result, parsed, size.trans len, rfl, rfl⟩
  · rintro ⟨⟨hw, ho⟩, bytes, inp, h, ok, _, parsed, len, rfl, rfl⟩
    have size := (payload_complete ok (by rw [executable_eq]; exact parsed)).1
    have pos := (prefix_bounds ok).1
    exact ⟨⟨hw, ho, by omega⟩, bytes, inp, h, ok, by omega, by rw [body_eq ok]; exact parsed, rfl⟩

def residentABI (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    Option (List UInt8) := do
  guard (cap ≤ slots * page)
  let (_, r) ← checked input work output cap
  return r.output.toList

def pagedABI (input : Option (List Byte)) (work output : Bool) (cap : Nat)
    (initial : Memory) : Option (List UInt8) := do
  guard (slots * page < cap ∧ cap ≤ maximum)
  let (h, r) ← checked input work output cap
  let tape : ByteArray := ⟨(h.tape.map UInt8.ofBitVec).toArray⟩
  return Physical.observed (slotAt tape) initial (memory r.output) r.output.size

/-- The size check belongs to the public entry. There is no valid
resident presentation above 128 KiB. -/
theorem residentABI_eq (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    residentABI input work output cap = (do
      guard (cap ≤ 131072)
      return (← specification input work output cap).2.output.toList) := by
  rw [residentABI, checked_eq]
  rfl

/-- Observe the page callback bytes in delivery order. The result is
independent of the initial contents of all 64 physical slots. -/
theorem pagedABI_eq (input : Option (List Byte)) (work output : Bool) (cap : Nat)
    (initial : Memory) :
    pagedABI input work output cap initial = (do
      guard (131072 < cap ∧ cap ≤ 4000000)
      return (← specification input work output cap).2.output.toList) := by
  rw [pagedABI, checked_eq]
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  rintro ⟨_, r⟩ _
  simp only [Physical.observed_eq, pure, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have pos : i < r.output.size := by simpa using hi
  simp [memory, Array.getElem?_eq_getElem pos]

/-- The caller checks the serialized size, queries z16_size, applies
the expansion limit, then provides exactly the requested output span.
The C decoder independently re-reads the prefix. -/
def resident : ReleaseHost.Decoder := fun item physical => do
  let 0x04 :: rest := item.data.toList | none
  let input := some (rest.map UInt8.toBitVec)
  guard (rest.length + 1 ≤ physical ∧ physical ≤ 4000000)
  let cap ← sizeABI input true
  guard (cap ≤ 16 * physical)
  residentABI input true true cap

theorem resident_eq : resident = ZstdHost.decode := by
  funext item physical
  rw [ZstdHost.decode_eq, ← decode_eq]
  unfold resident decode
  split
  case h_2 => split <;> first | rfl | grind
  rename_i rest itemEq
  rw [itemEq]
  simp only [sizeABI, residentABI, checked, admitted, List.length_map, bind,
    Option.bind_some, Option.bind_assoc]
  by_cases valid : rest.length + 1 ≤ physical ∧ physical ≤ 4000000
  · cases ok : readPrefix (rest.map UInt8.toBitVec) with
    | none => simp [guard, valid, maximum]
    | some h =>
      have adm := ok
      rw [readPrefix_eq] at adm
      have pos := (prefix_bounds adm).1
      by_cases expand : h.size ≤ 16 * physical
      · cases parsed : body h with
        | none => simp [guard, valid, maximum, expand, slots, page, parsed]
        | some r =>
          have parsedWire := parsed
          rw [body_eq adm] at parsedWire
          have len := (payload_complete adm (by rw [executable_eq]; exact parsedWire)).1
          simp [guard, valid, maximum, expand, slots, page, parsed, len, Nat.ne_of_gt pos]
          rfl
      · simp [guard, valid, maximum, expand]; rfl
  · simp [guard, valid, maximum]; rfl

theorem z16_plan_source : z16Function! "z16_plan" =
"_Bool z16_plan(Z16Workspace *work, const uint8_t *body, size_t body_size, uint8_t *slots, size_t decoded_size, uint16_t *last_use) {
    if (!last_use || decoded_size <= SLOTS * PAGE || decoded_size > MAX_BYTES)
        return 0;
    Output out = {.base = slots, .size = (unsigned int)decoded_size, .last_use = last_use};
    for (unsigned int i = 0; i < (out.size + PAGE - 1) / PAGE; ++i)
        last_use[i] = (uint16_t)i;
    return decode(work, (Input){body, body_size}, &out);
}" := rfl

/-- z16_plan uses the same decoder. A source is first recorded at its
own arrival, then at the destination page of each later match read. -/
def planABI (input : Option (List Byte)) (work output table : Bool) (cap : Nat) :
    Option (List Nat) := do
  guard (table ∧ slots * page < cap ∧ cap ≤ maximum)
  let (_, r) ← checked input work output cap
  return (List.range ((cap + page - 1) / page)).map fun src =>
    (lastUse r.trace src).toUInt16.toNat

theorem planABI_eq (input : Option (List Byte)) (work output table : Bool) (cap : Nat) :
    planABI input work output table cap = (do
      guard (table ∧ 131072 < cap ∧ cap ≤ 4000000)
      let (_, r) ← specification input work output cap
      return (List.range ((cap + 2047) / 2048)).map (lastUse r.trace)) := by
  rw [planABI, checked_eq, show cap + page - 1 = cap + 2047 by unfold page; omega]
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  rintro ⟨h, r⟩ ok
  simp [specification, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, bytes, _, p, adm, result, done, size, rfl, rfl⟩ := ok
  let item : ByteArray := ⟨(0x04 :: bytes.map UInt8.ofBitVec).toArray⟩
  have parsed : decodeWith wire item 4000000 = some result := by
    simp [decodeWith, item, Function.comp_def, adm, done]
  simp only [pure, Option.some.injEq, page]
  apply List.map_congr_left
  intro src present
  rw [List.mem_range] at present
  have bound := (lastUse_bound parsed (src := src) (by omega)).2
  exact Nat.mod_eq_of_lt bound

end RegScript.Zstd.Native
