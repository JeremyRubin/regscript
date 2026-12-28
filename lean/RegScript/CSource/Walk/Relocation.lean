import RegScript.CSource.Walk.ReaderBounds

namespace RegScript.CSource.Walk.ProgramReader

/-- One LP64 byte allocation containing the program. Two placements
need agree only on the program bytes, including when a range is empty. -/
structure Placement (program : Bytes) where
  memory : Bytes
  base : Nat
  fits : memory.length < 2^64
  backed : base + program.length ≤ memory.length
  contents : (memory.drop base).take program.length = program

namespace Placement

variable {program : Bytes} (a b : Placement program) {start len pos offset : Nat}

def reader (a : Placement program) (start len pos : Nat) : Reader :=
  ⟨⟨some (a.base + start),len⟩,pos⟩

theorem live (within : start + len ≤ program.length) (cursor : pos ≤ len) :
    (a.reader start len pos).Live a.memory (2^64-1) := by
  have := a.backed
  have := a.fits
  exact ⟨cursor,by change len ≤ _; omega,by change a.base + start + len ≤ _; omega,by simp [reader]⟩

theorem unread (within : start + len ≤ program.length) (pos : Nat) :
    (a.reader start len pos).unread a.memory = (program.drop (start + pos)).take (len - pos) := by
  have enough : len - pos ≤ program.length - (start + pos) := by omega
  simpa only [Reader.unread, reader, Option.getD_some, Nat.add_assoc, List.drop_take,
    List.take_take, List.drop_drop, Nat.min_eq_left enough] using
    congrArg (fun bytes : Bytes => (bytes.drop (start + pos)).take (len - pos)) a.contents

/-- Both byte helpers see the same byte. The advanced readers have
the same unread suffix even when it ends at the allocation boundary. -/
theorem relocate_byte (within : start + len ≤ program.length) (inside : pos < len) :
    let r := a.reader start len pos
    let t := b.reader start len pos
    ∃ x, peek a.memory r = some (r,x) ∧ peek b.memory t = some (t,x) ∧
      next a.memory r = some (r.skip 1,x) ∧ next b.memory t = some (t.skip 1,x) ∧
      (r.skip 1).unread a.memory = (t.skip 1).unread b.memory := by
  obtain ⟨x,_,pa,na,_,ha⟩ := resident (a.live within (Nat.le_of_lt inside)) inside
  obtain ⟨y,_,pb,nb,_,hb⟩ := resident (b.live within (Nat.le_of_lt inside)) inside
  have same := (a.unread within pos).trans (b.unread within pos).symm
  rw [ha,hb] at same
  obtain ⟨rfl,tail⟩ := List.cons.inj same
  exact ⟨x,pa,pb,na,nb,tail⟩

/-- Form each address and subtract the program base in its own allocation.
An offset equal to the range length is permitted for address formation. -/
theorem relocate_position (small : program.length < 2^32) (within : start + len ≤ program.length)
    (cursor : pos ≤ len) (inside : offset ≤ len) :
    let r := a.reader start len pos
    let t := b.reader start len pos
    address a.memory r offset = some (a.base + start + offset) ∧
    address b.memory t offset = some (b.base + start + offset) ∧
    position a.memory a.base r offset = some (start + offset).toUInt32 ∧
    position b.memory b.base t offset = some (start + offset).toUInt32 ∧
    (start + offset).toUInt32.toNat = start + offset := by
  have fits := Nat.lt_of_le_of_lt within small
  have left := a.live within cursor
  have right := b.live within cursor
  exact ⟨(address_eq left rfl inside).1,(address_eq right rfl inside).1,
    (position_eq left rfl fits inside).1,position_eq right rfl fits inside⟩

theorem relocate_range (small : program.length < 2^32) (within : start + len ≤ program.length) :
    let r := a.reader start len 0
    let t := b.reader start len 0
    range a.memory a.base start len = some r.toSpan ∧
    range b.memory b.base start len = some t.toSpan ∧ r.unread a.memory = t.unread b.memory := by
  have fits := Nat.lt_of_le_of_lt within small
  have borrow (p : Placement program) := range_live (memory := p.memory) (base := p.base)
    (by have := p.backed; omega) fits
  exact ⟨(borrow a).1,(borrow b).1,(a.unread within 0).trans (b.unread within 0).symm⟩

/-- A frame records offsets. Saving in one placement and resuming
in another restores the caller at the new base, with the same suffix. -/
theorem relocate_resume (small : program.length < 2^32) (within : start + len ≤ program.length)
    (cursor : pos ≤ len) (callee : Reader) :
    let r := a.reader start len pos
    let t := b.reader start len pos
    (do
      let saved ← position a.memory a.base r 0
      resume b.memory b.base callee ⟨saved,r.len.toUInt32,r.pos.toUInt32⟩) = some t ∧
      t.Live b.memory (2^64-1) ∧ r.unread a.memory = t.unread b.memory := by
  obtain ⟨_,_,pa,pb,_⟩ := a.relocate_position b small within cursor (Nat.zero_le _)
  refine ⟨?_,b.live within cursor,(a.unread within pos).trans (b.unread within pos).symm⟩
  rw [pa,← pb]
  exact resume_position callee (b.live within cursor) rfl (Nat.lt_of_le_of_lt within small)

end Placement
end RegScript.CSource.Walk.ProgramReader
