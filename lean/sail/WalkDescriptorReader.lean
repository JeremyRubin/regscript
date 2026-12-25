import WalkSpanFresh
import VerifierOperandWord
import VerifierOperandReader

/-! The descriptor pass uses the same reader as the body pass. Relate its
  unread suffix to the byte lists used by the two linked reader lemmas. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}

abbrev FieldReader (v : Registers) (m : RAM) (origin len : Nat) (xs : ReleaseDirectory.Wire) :=
  OperandReader (programReader v) origin len m (ReleaseDirectory.bytes xs)

/-- At offset 18392 the bank loop reads a capacity word. The later
    descriptor pass reuses its first byte for the arity extension. -/
structure FieldBounds (domain : Nat → Prop) (v : Registers) (origin len : Nat) : Prop where
  stack : Mapped domain 18396 (v 2)
  room : v 2+18396 < 2^64
  program : Mapped domain len origin
  nonnull : origin ≠ 0
  endPtr : origin+len < 2^64
  apart : origin+len ≤ v 2 ∨ v 2+18396 ≤ origin

theorem FieldBounds.header (bounds : FieldBounds domain v origin len) :
    Mapped domain 24 (programReader v) := by
  intro k lo hi
  unfold programReader at lo hi
  exact bounds.stack k (by omega) (by omega)

theorem FieldBounds.spans (bounds : FieldBounds domain v origin len) :
    SpanBounds domain v origin len :=
  ⟨fun k lo hi => bounds.stack k lo (by omega), bounds.nonnull, bounds.endPtr⟩

theorem FieldReader.cursor (h : FieldReader v m origin len xs) :
    ProgramReader v m origin (len-xs.length) len := by
  have cursor := h.pos
  rw [ReleaseDirectory.bytes, List.length_map] at cursor
  exact ⟨h.data, h.size, cursor, Nat.sub_le _ _⟩

def FieldWrites (v : Registers) (dest size : Nat) (a m : RAM) :=
  ∀ k, (k < v 2+10080 ∨ v 2+10088 ≤ k) → (k < dest ∨ dest+size ≤ k) → a k = m k

structure FieldResult (v : Registers) (m a : RAM) (origin len dest size : Nat)
    (result : Option (Nat × ReleaseDirectory.Wire)) : Prop where
  writes : FieldWrites v dest size a m
  success : ∀ n rest, result = some (n, rest) →
    FieldReader v a origin len rest ∧ readLE a size dest = n

def FieldSlot (v : Registers) (dest size : Nat) :=
  v 2 ≤ dest ∧ dest+size ≤ v 2+18396 ∧ (dest+size ≤ v 2+10064 ∨ v 2+10088 ≤ dest)

theorem FieldSlot.separate (place : FieldSlot v dest size) (bounds : FieldBounds domain v origin len) :
    dest+size ≤ 2^64 ∧ (dest+size ≤ programReader v ∨ programReader v+24 ≤ dest) ∧
      (dest+size ≤ origin ∨ origin+len ≤ dest) := by
  have := bounds.apart
  have := bounds.room
  unfold FieldSlot at place
  unfold programReader
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
