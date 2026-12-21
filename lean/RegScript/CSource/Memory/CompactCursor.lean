import RegScript.CSource.Memory.CompactRun

namespace RegScript.CSource.CompactIR
open RestrictedC (compactProgram)

attribute [local irreducible] Reader.load Reader.take
set_option maxRecDepth 4096

def expectedLong (memory : Bytes) (r : Reader) (tag : UInt8) : Reply :=
  let width := compactProgram.width tag
  match Reader.payload r memory width with
  | none => ⟨r,false,none⟩
  | some (xs,next) =>
    let n := compactProgram.accumulate 0 compactProgram.initial xs
    ⟨next,decide (compactProgram.minimum.eval width ≤ n),some n⟩

/-- The payload is borrowed at the old cursor, even when the
noncanonical return path leaves the cursor past the entire span. -/
theorem long_eq {memory : Bytes} {r : Reader} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (tag : UInt8) (shift : tag.toNat - compactProgram.marker < 32)
    (positive : 0 < compactProgram.width tag) (room : compactProgram.width tag ≤ 8) :
    long compactProgram memory r tag = some (expectedLong memory r tag) := by
  let w := compactProgram.width tag
  have fits : w < 2^32 := by omega
  dsimp only [expectedLong]
  rw [Reader.payload_step h,Reader.unread_length h]
  by_cases available : w ≤ r.len - r.pos
  · obtain ⟨base,ptr⟩ : ∃ b, r.data = some b := by
      cases e : r.data with
      | none => have empty := h.nullEmpty e; omega
      | some b => exact ⟨b,rfl⟩
    have borrowed := Reader.borrowed_bytes h available
    simp only [ptr,Option.map_some,Option.getD_some] at borrowed
    have len : 0 + ((r.unread memory).take w).length = w := by
      rw [List.length_take, Reader.unread_length h, Nat.min_eq_left available,Nat.zero_add]
    have word := digits_eq _ w 0 0 len room
    simp only [long,guard,shift,fits,↓reduceIte,Reader.take_eq,show compactProgram.width tag = w by rfl,
      available,ptr,Option.map_some,bind,Option.bind_some,pure,Bool.not_true,Bool.false_eq_true,
      borrowed,show compactProgram.initial.toUInt64 = 0 by rfl]
    cases got : digits compactProgram w ((r.unread memory).take w) 0 0 with
    | none => rw [got] at word; contradiction
    | some value =>
      rw [got,Option.map_some] at word
      rw [Option.bind_some,Option.some.inj word]
      rfl
  · simp only [long,guard,shift,fits,Reader.take_eq,show compactProgram.width tag = w by rfl,
      available,↓reduceIte]
    rfl

def expected (memory : Bytes) (r : Reader) : Reply :=
  match Reader.byte? memory r with
  | none => ⟨r,false,none⟩
  | some (tag,next) =>
    if tag.toNat < compactProgram.marker then ⟨next,true,some tag.toNat⟩
    else expectedLong memory next tag

theorem accept_eq (memory : Bytes) (r : Reader) :
    (expected memory r).accept =
      compactProgram.run (Reader.byte? memory) (fun cur width => Reader.payload cur memory width) r := by
  unfold RestrictedC.CompactProgram.run expected
  cases Reader.byte? memory r with
  | none => rfl
  | some pair =>
    obtain ⟨tag,next⟩ := pair
    simp only [bind,Option.bind_some]
    split
    · rfl
    · dsimp only [expectedLong]
      cases Reader.payload next memory (compactProgram.width tag) with
      | none => rfl
      | some p => simp [Reply.accept,guard]

end RegScript.CSource.CompactIR
