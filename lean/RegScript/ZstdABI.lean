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
open RestrictedC

set_option maxRecDepth 8192 in
theorem z16_decode_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "z16_decode" ["-D_FORTIFY_SOURCE=0"] =
      wholeEntry.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 8192 in
theorem z16_decode_p2_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "z16_decode_p2" ["-D_FORTIFY_SOURCE=0"] =
      visitEntry.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 8192 in
theorem z16_plan_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "z16_plan" ["-D_FORTIFY_SOURCE=0"] =
      planEntry.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private theorem prefix_caps {bytes h} (ok : readPrefix bytes = some h) :
    bytes.length < maximum ∧ h.size ≤ maximum := by
  simp [readPrefix, finishPrefix, PrefixProgram.tapeBits, guard, Option.bind_eq_some_iff] at ok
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
  let size := ((input.bind readPrefix).map Prefix.size).getD 0
  guard (sizeQuery.accept (size != 0) hasSize)
  return size

private theorem size_step (input : Option (List Byte)) (hasSize : Bool) :
    sizeABI input hasSize = (do
      let bytes ← input
      let h ← readPrefix bytes
      guard hasSize
      return h.size) := by
  cases input with
  | none => rfl
  | some bytes =>
    cases ok : readPrefix bytes with
    | none => cases hasSize <;> simp [sizeABI, sizeQuery, SizeCheck.accept, guard, ok] <;> rfl
    | some h =>
      have adm := ok
      rw [readPrefix_eq] at adm
      have pos := (prefix_bounds adm).1
      cases hasSize <;>
        simp [sizeABI, sizeQuery, SizeCheck.accept, guard, ok, Nat.ne_of_gt pos] <;> rfl

theorem sizeABI_eq (input : Option (List Byte)) (hasSize : Bool) :
    sizeABI input hasSize = (do
      guard hasSize
      return (← admit (← input) 4000000).size) := by
  cases input <;> cases hasSize <;> simp [size_step, readPrefix_eq, guard]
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

private def Arguments : OutputKind → Type
  | .resident => Unit
  | .visit => Memory
  | .plan => Bool

private def Response : OutputKind → Type
  | .resident | .visit => List UInt8
  | .plan => List Nat

private def hasTable : (kind : OutputKind) → Arguments kind → Bool
  | .resident, _ | .visit, _ => false
  | .plan, present => present

/-- The program decides which effects the entry exposes. The plan
starts each page at its own arrival, as in lastUse. -/
private def report (h : Prefix) (r : Result) (cap : Nat) :
    (kind : OutputKind) → Arguments kind → Response kind
  | .resident, _ => r.output.toList
  | .visit, initial =>
    let tape : ByteArray := ⟨(h.tape.map UInt8.ofBitVec).toArray⟩
    Physical.observed (slotAt tape) initial (memory r.output) r.output.size
  | .plan, _ =>
    (List.range (pageCount cap page)).map fun src => (lastUse r.trace src).toUInt16.toNat

private def runEntry (p : EntryProgram) (input : Option (List Byte)) (work output : Bool)
    (cap : Nat) (args : Arguments p.output) : Option (Response p.output) := do
  guard (p.check.accept (slots * page) maximum cap (hasTable p.output args))
  let (h, r) ← checked input work output cap
  return report h r cap p.output args

def residentABI (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    Option (List UInt8) := runEntry wholeEntry input work output cap ()

def pagedABI (input : Option (List Byte)) (work output : Bool) (cap : Nat)
    (initial : Memory) : Option (List UInt8) := runEntry visitEntry input work output cap initial

def planABI (input : Option (List Byte)) (work output table : Bool) (cap : Nat) :
    Option (List Nat) := runEntry planEntry input work output cap table

private theorem resident_step (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    residentABI input work output cap = (do
      guard (cap ≤ slots * page)
      let (_, r) ← checked input work output cap
      return r.output.toList) := by
  simp [residentABI, runEntry, wholeEntry, DecodeCheck.accept, report, guard]
  rfl

/-- Each admitted caller capacity survives the cast to unsigned. The
page-count computation fits and a planner can store each initial index
as uint16_t before the first call to decode. -/
theorem entry_bounds {cap : Nat} {table : Bool}
    (ok : wholeEntry.check.accept (slots * page) maximum cap false ∨
      visitEntry.check.accept (slots * page) maximum cap false ∨
      planEntry.check.accept (slots * page) maximum cap table) :
    cap < 2^32 ∧ cap + page < 2^32 ∧
    ∀ i < pageCount cap page, i.toUInt16.toNat = i := by
  simp [wholeEntry, visitEntry, planEntry, DecodeCheck.accept, slots, page, maximum] at ok
  simp only [page, pageCount]
  refine ⟨by omega, by omega, ?_⟩
  intro i lower
  exact Nat.mod_eq_of_lt (by omega : i < 65536)

/-- The size check belongs to the public entry. There is no valid
resident presentation above 128 KiB. -/
theorem residentABI_eq (input : Option (List Byte)) (work output : Bool) (cap : Nat) :
    residentABI input work output cap = (do
      guard (cap ≤ 131072)
      return (← specification input work output cap).2.output.toList) := by
  rw [resident_step, checked_eq]
  rfl

/-- Observe the page callback bytes in delivery order. The result is
independent of the initial contents of all 64 physical slots. -/
theorem pagedABI_eq (input : Option (List Byte)) (work output : Bool) (cap : Nat)
    (initial : Memory) :
    pagedABI input work output cap initial = (do
      guard (131072 < cap ∧ cap ≤ 4000000)
      return (← specification input work output cap).2.output.toList) := by
  simp only [pagedABI, runEntry, visitEntry, DecodeCheck.accept, Bool.and_eq_true,
    decide_eq_true_eq, checked_eq, report, guard, slots, page, maximum]
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  rintro ⟨_, r⟩ _
  simp only [Physical.observed_eq, pure]
  apply congrArg some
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
  simp only [size_step, resident_step, checked, admitted, List.length_map, bind,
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

theorem planABI_eq (input : Option (List Byte)) (work output table : Bool) (cap : Nat) :
    planABI input work output table cap = (do
      guard (table ∧ 131072 < cap ∧ cap ≤ 4000000)
      let (_, r) ← specification input work output cap
      return (List.range ((cap + 2047) / 2048)).map (lastUse r.trace)) := by
  simp only [planABI, runEntry, planEntry, DecodeCheck.accept, hasTable, Bool.and_eq_true,
    decide_eq_true_eq, checked_eq, report, guard, slots, page, maximum, and_assoc, pageCount,
    show cap + 2048 - 1 = cap + 2047 by omega]
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  rintro ⟨h, r⟩ ok
  simp [specification, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, bytes, _, p, adm, result, done, size, rfl, rfl⟩ := ok
  let item : ByteArray := ⟨(0x04 :: bytes.map UInt8.ofBitVec).toArray⟩
  have parsed : decodeWith wire item 4000000 = some result := by
    simp [decodeWith, item, Function.comp_def, adm, done]
  simp only [pure]
  apply congrArg some
  apply List.map_congr_left
  intro src present
  rw [List.mem_range] at present
  have bound := (lastUse_bound parsed (src := src) (by omega)).2
  exact Nat.mod_eq_of_lt bound

end RegScript.Zstd.Native
