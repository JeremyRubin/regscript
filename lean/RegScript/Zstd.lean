import RegScript.WordEncoding
import RegScript.ZstdBounds
import RegScript.ZstdCopy
import RegScript.ZstdFse

/-! Admission and resource bounds for the compact Zstd profile. A body starts
after its selector. The caller supplies the serialized witness size and
enforces the 16× expansion rule before providing output storage. The
sequence trace below is arbitrary, with no assumption of valid entropy
coding. RegScript.ZstdDecode instantiates it with the parsed payload. -/
namespace RegScript.Zstd

open WordEncoding (Byte unpackCompact)

structure Prefix where
  size : Nat
  tape : List Byte
  payload : List Byte

def choiceBits (size : Nat) := 6 * ((size + 2047) / 2048 - 64)

private def lengthBytes (tag : Byte) :=
  if tag < 253 then 1 else if tag = 253 then 3 else 5

/-- Parse a canonical length and split off exactly the schedule bytes.
A 0xff marker cannot denote a size within this profile. -/
def admit (body : List Byte) (physical : Nat) : Option Prefix := do
  let tag ← body.head?
  let width := lengthBytes tag
  let size := (← unpackCompact (body.take width)).toNat
  let tail := body.drop width
  let bits := choiceBits size
  let bytes := (bits + 7) / 8
  let tape := tail.take bytes
  guard (0 < size ∧ size ≤ 4000000 ∧ size ≤ 16 * physical)
  guard (body.length + 1 ≤ physical ∧ physical ≤ 4000000)
  guard (bytes < tail.length ∧ (bytes = 0 → tail.length ≤ size))
  if bits % 8 ≠ 0 then
    let last ← tape.getLast?
    guard (last.toNat < 2 ^ (bits % 8))
  return ⟨size, tape, tail.drop bytes⟩

theorem prefix_bounds {body physical h} (ok : admit body physical = some h) :
    0 < h.size ∧ h.size ≤ 4000000 ∧ h.size ≤ 16 * physical ∧
    h.tape.length = (choiceBits h.size + 7) / 8 ∧
    h.tape.length ≤ 1418 ∧ (h.tape.isEmpty ↔ h.size ≤ 131072) ∧
    0 < h.payload.length ∧ (h.size ≤ 131072 → h.payload.length ≤ h.size) := by
  simp [admit, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨tag, _, word, _, limits, _, room, res⟩ := ok
  split at res
  · simp only [Option.some.injEq] at res
    subst h
    simp [choiceBits] at *
    omega
  · simp [Option.bind_eq_some_iff] at res
    obtain ⟨_, _, _, rfl⟩ := res
    simp [choiceBits] at *
    omega

/-- A packed slot may straddle two bytes. Both belong to the schedule,
including on the last short page. -/
theorem slot_read {body physical h page} (ok : admit body physical = some h)
    (scheduled : 64 ≤ page) (present : page * 2048 < h.size) :
    let bit := (page - 64) * 6
    bit / 8 + (if bit % 8 > 2 then 2 else 1) ≤ h.tape.length := by
  have len := (prefix_bounds ok).2.2.2.1
  dsimp only [choiceBits] at len ⊢
  split <;> omega

/-- The counts bound applies even on a rejected trace. Only a successful
trace must fill the declared output exactly. -/
theorem witness_bound {body physical h} (ok : admit body physical = some h)
    (trace : List ZstdBounds.Block) :
    let r := ZstdBounds.decode h.size trace
    r.written ≤ 16 * physical ∧ r.literals + 3 * r.attempts ≤ 16 * physical ∧
      r.blocks ≤ 3907 ∧ (r.complete → r.written = h.size) := by
  have cap := (prefix_bounds ok).2.2.1
  have work := ZstdBounds.decode_bounds h.size trace
  have maxWork := ZstdBounds.max_work h.size trace
  exact ⟨Nat.le_trans work.2.1 cap, Nat.le_trans work.2.2.1 cap,
    maxWork.2.2.1, work.2.2.2⟩

example : (admit [4, 0x00] 3).isSome = true := by decide
example : (admit [4, 0x00] 4000001).isSome = false := by decide
example : (admit [253, 4, 0, 0x00] 5).isSome = false := by decide
example : (admit [254, 1, 0, 2, 0, 63, 0] 8193).isSome = true := by decide
example : (admit [254, 1, 0, 2, 0, 64, 0] 8193).isSome = false := by decide
example : (admit [254, 1, 0, 2, 0, 63, 0] 8192).isSome = false := by decide

end RegScript.Zstd
