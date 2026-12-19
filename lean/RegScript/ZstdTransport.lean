import RegScript.ZstdABI

/-! Keep the P2 choices alongside the decoded leaf. Decoding verifies
all compression reads. The caller must also check execution reads. -/
namespace RegScript.ZstdTransport

open WordEncoding (Byte)
open Zstd

structure Candidate where
  program : List UInt8
  schedule : Option ByteArray

abbrev Decoder := ByteArray → Nat → Option Candidate

private def pack (xs : List Byte) : ByteArray := ⟨(xs.map UInt8.ofBitVec).toArray⟩

def usingReaders (readers : Readers) : Decoder := fun item physical => do
  let 0x04 :: body := item.data.toList | none
  let h ← admit (body.map UInt8.toBitVec) physical
  let result ← payload readers h
  return ⟨result.output.toList, if h.tape.isEmpty then none else some (pack h.tape)⟩

def spec := usingReaders wire

def decode := usingReaders executable

theorem decode_eq : decode = spec := by rw [decode, executable_eq]; rfl

/-- Every scheduled item uses the five-byte length encoding. Retain its
tape only after the paged decoder has accepted the complete payload. -/
private def dispatch (initial : FourHNative.Memory) (body : List Byte) (cap : Nat) :
    Option Candidate := do
  if cap ≤ 131072 then
    return ⟨← Native.residentABI (some body) true true cap, none⟩
  let program ← Native.pagedABI (some body) true true cap initial
  let tape := (body.drop 5).take ((choiceBits cap + 7) / 8)
  return ⟨program, some (pack tape)⟩

def native (initial : FourHNative.Memory) : Decoder := fun item physical => do
  let 0x04 :: rest := item.data.toList | none
  guard (rest.length + 1 ≤ physical ∧ physical ≤ 4000000)
  let body := rest.map UInt8.toBitVec
  let cap ← Native.sizeABI (some body) true
  guard (cap ≤ 16 * physical)
  dispatch initial body cap

private theorem after_size {body tail : List Byte} {n : Nat}
    (parsed : Native.prefixLength body = some (n, tail)) (large : 131072 < n) :
    tail = body.drop 5 := by
  cases body with
  | nil => contradiction
  | cons tag bytes =>
    simp only [Native.prefixLength, bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨_, _, parsed⟩ := parsed
    split at parsed
    · cases parsed
      have := tag.isLt
      omega
    split at parsed
    · match bytes with
      | [] | [_] => contradiction
      | a::b::bs =>
        simp [Native.extendedSize, RestrictedC.prefixProgram, guard, Option.bind_eq_some_iff] at parsed
        have := Native.le16_lt a.isLt b.isLt
        omega
    · match bytes with
      | [] | [_] | [_,_] | [_,_,_] => contradiction
      | a::b::c::d::bs =>
        simp [Native.extendedSize, RestrictedC.prefixProgram, guard, Option.bind_eq_some_iff] at parsed
        exact parsed.2.2.symm

private theorem tape_eq {body : List Byte} {h : Prefix}
    (ok : admit body 4000000 = some h) (large : 131072 < h.size) :
    (body.drop 5).take ((choiceBits h.size + 7) / 8) = h.tape := by
  have len := (prefix_bounds ok).2.2.2.1
  rw [← Native.readPrefix_eq] at ok
  simp only [Native.readPrefix, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, ⟨n, tail⟩, parsed, done⟩ := ok
  have shape : h.size = n ∧ h.tape <+: tail := by
    simp only [Native.finishPrefix, bind, Option.bind_eq_some_iff] at done
    obtain ⟨_, _, _, _, rest⟩ := done
    split at rest <;> simp only [Option.bind_eq_some_iff] at rest
    · obtain ⟨_, _, _, _, _, _, eq⟩ := rest
      cases eq
      exact ⟨rfl, List.take_prefix ..⟩
    · obtain ⟨_, _, eq⟩ := rest
      cases eq
      exact ⟨rfl, List.take_prefix ..⟩
  rw [← len, ← after_size parsed (shape.1 ▸ large)]
  obtain ⟨more, eq⟩ := shape.2
  rw [← eq, List.take_left]

private theorem dispatch_eq (initial : FourHNative.Memory) {body : List Byte} {h : Prefix}
    (ok : admit body 4000000 = some h) :
    dispatch initial body h.size = (do
      let result ← payload wire h
      return ⟨result.output.toList, if h.tape.isEmpty then none else some (pack h.tape)⟩) := by
  have cap := (prefix_bounds ok).2.1
  have resident := (prefix_bounds ok).2.2.2.2.2.1
  cases parsed : payload wire h with
  | none =>
    by_cases small : h.size ≤ 131072 <;>
      simp [dispatch, small, Native.residentABI_eq, Native.pagedABI_eq, Native.specification,
        guard, ok, parsed]
  | some r =>
    have len := (payload_complete ok (by rw [executable_eq]; exact parsed)).1
    by_cases small : h.size ≤ 131072
    · simp [dispatch, small, Native.residentABI_eq, Native.specification,
        guard, ok, parsed, len, resident]
    · have large := Nat.lt_of_not_ge small
      simp [dispatch, small, Native.pagedABI_eq, Native.specification,
        guard, ok, parsed, len, resident, cap, large, tape_eq ok large]

theorem native_eq (initial : FourHNative.Memory) : native initial = spec := by
  funext item physical
  unfold native spec usingReaders
  split
  case h_2 => rfl
  rename_i rest _
  simp only [Native.sizeABI_eq, ← Native.admitted_eq (physical := physical), Native.admitted,
    Native.readPrefix_eq, List.length_map, Native.maximum, bind, Option.bind_assoc,
    Option.bind_some]
  by_cases valid : rest.length + 1 ≤ physical ∧ physical ≤ 4000000
  · cases parsed : admit (rest.map UInt8.toBitVec) 4000000 with
    | none => simp [guard, valid]
    | some h =>
      by_cases expand : h.size ≤ 16 * physical
      · simp [guard, valid, expand, dispatch_eq initial parsed]
      · simp [guard, valid, expand]; rfl
  · simp [guard, valid]; rfl

/-- The checked schedule belongs to this exact output, including the
short last page. An absent tape characterizes the resident size range. -/
theorem spec_bounds {item : ByteArray} {physical : Nat} {c : Candidate}
    (ok : spec item physical = some c) :
    0 < c.program.length ∧ c.program.length ≤ 4000000 ∧ c.program.length ≤ 16 * physical ∧
      (c.schedule = none ↔ c.program.length ≤ 131072) ∧
      ∀ tape ∈ c.schedule, tape.size = (choiceBits c.program.length + 7) / 8 ∧ tape.size ≤ 1418 := by
  unfold spec usingReaders at ok
  split at ok <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨h, admitted, result, output, last⟩ := ok
  cases last
  obtain ⟨positive, cap, expansion, bytes, bound, resident, _⟩ := prefix_bounds admitted
  have len := (payload_complete admitted (by rw [executable_eq]; exact output)).1
  simp only [Array.length_toList, len]
  refine ⟨positive, cap, expansion, ?_⟩
  split
  next small => exact ⟨iff_of_true rfl (resident.mp small), fun _ h => by contradiction⟩
  next large =>
    refine ⟨iff_of_false (by simp) (mt resident.mpr large), ?_⟩
    intro tape present
    cases present
    simp only [pack, ByteArray.size, List.size_toArray, List.length_map]
    exact ⟨bytes, bound⟩

/-- Project the scheduled decoder onto the existing resident-only entry. -/
def resident (decode : Decoder) : ReleaseHost.Decoder := fun item physical => do
  let candidate ← decode item physical
  guard candidate.schedule.isNone
  return candidate.program

theorem resident_eq : resident spec = ZstdHost.decode := by
  funext item physical
  unfold resident spec usingReaders ZstdHost.decode
  rw [executable_eq]
  split
  case h_2 => split <;> first | rfl | grind
  rename_i rest itemEq
  rw [itemEq]
  simp only [bind, Option.bind_assoc]
  cases parsed : admit (rest.map UInt8.toBitVec) physical with
  | none => rfl
  | some h =>
    cases tape : h.tape.isEmpty <;> cases output : payload wire h <;>
      simp only [Option.bind_some, tape, output, guard] <;> rfl

end RegScript.ZstdTransport
