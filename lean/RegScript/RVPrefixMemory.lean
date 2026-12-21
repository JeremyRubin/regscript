import RegScript.RVPrefix
import RegScript.RVRam

/-! The prefix reader writes two records. A frame condition for each
store preserves the unread bytes, including the second tag load after
advancing the cursor and the final schedule byte after storing the tape. -/
namespace RegScript.RVPrefix
open RV64
open WordEncoding (Byte)

private def valid (ptr tape : Nat) (es : List Event) (mem : RAM) : Prop :=
  consistent es mem ∧ ∀ p, (p < ptr ∨ ptr+16 ≤ p) → (p < tape ∨ tape+8 ≤ p) →
    applyStores es mem p = mem p

private theorem done {ptr tape : Nat} {mem : RAM} : valid ptr tape [] mem :=
  ⟨trivial, fun _ _ _ => rfl⟩

private theorem load_ok {ptr tape n addr v : Nat} {mem : RAM} {es : List Event}
    (eq : readLE mem n addr = v) (next : valid ptr tape es mem) :
    valid ptr tape (.read n addr v :: es) mem :=
  ⟨⟨eq, next.1⟩, next.2⟩

private theorem store_ok {ptr tape addr v : Nat} {mem : RAM} {es : List Event}
    (field : addr = ptr ∨ addr = ptr+8 ∨ addr = tape)
    (next : valid ptr tape es (storeLE mem 8 addr v)) :
    valid ptr tape (.write 8 addr v :: es) mem := by
  refine ⟨next.1, fun p outside other => ?_⟩
  rw [applyStores, next.2 p outside other, store_outside _ _ _ _ _ (by omega)]

private structure Source (mem : RAM) (ptr tape base : Nat) (body : List Byte) : Prop where
  cursor : ptr+16 ≤ base ∨ base+body.length ≤ ptr
  output : tape+8 ≤ base ∨ base+body.length ≤ tape
  backing : ∀ i b, body[i]? = some b → (mem (base+i)).toNat = b.toNat

variable {mem : RAM} {ptr tape base : Nat} {tag : Byte} {rest : List Byte}

private theorem Source.store (s : Source mem ptr tape base rest) (addr v : Nat)
    (field : addr = ptr ∨ addr = ptr+8 ∨ addr = tape) :
    Source (storeLE mem 8 addr v) ptr tape base rest := by
  refine ⟨s.cursor, s.output, fun i b atByte => ?_⟩
  have bound : i < rest.length := (List.getElem?_eq_some_iff.mp atByte).choose
  have := s.cursor
  have := s.output
  rw [store_outside _ _ _ _ _ (by omega)]
  exact s.backing i b atByte

private theorem Source.tail (s : Source mem ptr tape base (tag::rest)) :
    Source mem ptr tape (base+1) rest := by
  obtain ⟨cursor, output, backing⟩ := s
  rw [List.length_cons] at cursor output
  refine ⟨by omega, by omega, fun i b atByte => ?_⟩
  rw [show base+1+i = base+(i+1) by omega]
  exact backing (i+1) b atByte

private theorem Source.head (s : Source mem ptr tape base (tag::rest)) :
    readLE mem 1 base = tag.toNat := by
  rw [readLE, readLE, Nat.mul_zero, Nat.add_zero]
  exact s.backing 0 tag rfl

private theorem schedule_ok (size : Nat) (s : Source mem ptr tape base rest)
    (cursor : readLE mem 8 ptr = base) :
    valid ptr tape (scheduleEvents ptr tape base size rest) mem := by
  let bits := bitsFor size
  let n := (bits+7)/8
  dsimp only [scheduleEvents]
  split
  · exact done
  next enough =>
    apply load_ok cursor
    apply store_ok (by omega)
    apply store_ok (by omega)
    apply store_ok (by omega)
    split
    · exact done
    next pad =>
      have h : bits/8 < rest.length := by omega
      have keep := ((s.store ptr (base+n) (by omega)).store (ptr+8)
        (rest.length-n) (by omega)).store tape base (by omega)
      apply load_ok _ done
      have atByte : rest[bits/8]? = some rest[bits/8] := getElem?_pos rest (bits/8) h
      rw [readLE, readLE, Nat.mul_zero, Nat.add_zero, lastByte,
        atByte, Option.getD_some]
      exact keep.backing _ _ atByte

private theorem checked_ok (size minimum : Nat) (s : Source mem ptr tape base rest)
    (record : ptr+16 ≤ tape ∨ tape+8 ≤ ptr) (cursor : readLE mem 8 ptr = base) :
    valid ptr tape (checkedEvents ptr tape base size minimum rest) mem := by
  unfold checkedEvents
  split
  · exact done
  apply store_ok (by omega)
  split
  · exact done
  apply schedule_ok size (s.store tape 0 (by omega))
  exact (read_same 8 ptr fun i lo hi => store_outside _ _ _ _ _ (by omega)).trans cursor

/-- Reloading the cursor after installing the new pointer and count
returns the pointer just installed, regardless of the previous bytes. -/
private theorem advanced (mem : RAM) (ptr base n : Nat) (fits : base < 2^64) :
    readLE (storeLE (storeLE mem 8 ptr base) 8 (ptr+8) n) 8 ptr = base := by
  have old := read_store mem 8 ptr base (by omega)
  exact (read_same 8 ptr fun i lo hi => store_outside _ _ _ _ _ (by omega)).trans old

private theorem length_ok (s : Source mem ptr tape base (tag::rest))
    (room : base+1+rest.length < 2^64) (record : ptr+16 ≤ tape ∨ tape+8 ≤ ptr)
    (marker : tag.toNat = 253 ∨ tag.toNat = 254) :
    valid ptr tape (lengthEvents ptr tape base tag.toNat rest) mem := by
  rcases marker with code | code
  · rw [code]
    match rest with
    | [] | [_] => exact done
    | a::b::tail =>
      simp only [List.length_cons] at room
      rw [lengthEvents]
      have keep := (s.store ptr (base+3) (by omega)).store (ptr+8) tail.length (by omega)
      apply store_ok (by omega)
      apply store_ok (by omega)
      apply load_ok (keep.head.trans code)
      apply load_ok keep.tail.tail.head
      apply load_ok keep.tail.head
      exact checked_ok _ _ keep.tail.tail.tail record (advanced _ _ _ _ (by omega))
  · rw [code]
    match rest with
    | [] | [_] | [_,_] | [_,_,_] => exact done
    | a::b::c::d::tail =>
      simp only [List.length_cons] at room
      rw [lengthEvents]
      have keep := (s.store ptr (base+5) (by omega)).store (ptr+8) tail.length (by omega)
      apply store_ok (by omega)
      apply store_ok (by omega)
      apply load_ok (keep.head.trans code)
      apply load_ok keep.tail.tail.head
      apply load_ok keep.tail.head
      apply load_ok keep.tail.tail.tail.tail.head
      apply load_ok keep.tail.tail.tail.head
      exact checked_ok _ _ keep.tail.tail.tail.tail.tail record (advanced _ _ _ _ (by omega))

private theorem tag_ok (s : Source mem ptr tape base (tag::rest))
    (room : base+1+rest.length < 2^64) (record : ptr+16 ≤ tape ∨ tape+8 ≤ ptr) :
    valid ptr tape (tagEvents ptr tape base tag.toNat rest) mem := by
  unfold tagEvents
  split
  · exact done
  split
  · exact store_ok (by omega) done
  have := tag.isLt
  exact length_ok s room record (by omega)

/-- Every load in the trace is supplied by byte memory after the
preceding stores. No byte outside Input and the tape pointer changes,
including when the prefix is rejected. -/
theorem memory (body : List Byte) (ptr tape base : Nat) {mem : RAM}
    (room : base + body.length < 2^64)
    (record : ptr+16 ≤ tape ∨ tape+8 ≤ ptr)
    (bytes : ptr+16 ≤ base ∨ base+body.length ≤ ptr)
    (out : tape+8 ≤ base ∨ base+body.length ≤ tape)
    (input : readLE mem 8 ptr = base) (len : readLE mem 8 (ptr+8) = body.length)
    (backing : ∀ i b, body[i]? = some b → (mem (base+i)).toNat = b.toNat) :
    consistent (events body ptr tape base) mem ∧
    ∀ p, (p < ptr ∨ ptr+16 ≤ p) → (p < tape ∨ tape+8 ≤ p) →
      applyStores (events body ptr tape base) mem p = mem p := by
  change valid ptr tape (events body ptr tape base) mem
  rw [events.eq_def]
  apply load_ok input
  split
  · exact done
  apply load_ok len
  split
  · exact done
  have source : Source mem ptr tape base body := ⟨bytes, out, backing⟩
  cases body with
  | nil => exact done
  | cons b bs =>
    rw [List.length_cons] at room
    have keep := (source.store ptr (base+1) (by omega)).store (ptr+8) bs.length (by omega)
    apply store_ok (by omega)
    apply store_ok (by omega)
    apply load_ok keep.head
    exact tag_ok keep (by omega) record

/-- Drive the linked bytes directly from RAM. The result and isolation
hold even for rejected headers that update the two records. -/
theorem drive_read_prefix (r : Registers) (body : List Byte) {ptr tape base : Nat} {mem : RAM}
    (cursor : ptr+16 ≤ 2^64) (output : tape+8 ≤ 2^64) (room : base+body.length < 2^64)
    (record : ptr+16 ≤ tape ∨ tape+8 ≤ ptr)
    (bytes : ptr+16 ≤ base ∨ base+body.length ≤ ptr)
    (out : tape+8 ≤ base ∨ base+body.length ≤ tape)
    (input : readLE mem 8 ptr = base) (len : readLE mem 8 (ptr+8) = body.length)
    (backing : ∀ i b, body[i]? = some b → (mem (base+i)).toNat = b.toNat) :
    ∃ after, (call readPrefixBytes 81 ptr tape r).drive mem =
        (.ret (if base = 0 then 0 else ((Zstd.Native.readPrefix body).map Zstd.Prefix.size).getD 0),
          after) ∧
      ∀ p, (p < ptr ∨ ptr+16 ≤ p) → (p < tape ∨ tape+8 ≤ p) → after p = mem p := by
  obtain ⟨ok, same⟩ := memory body ptr tape base room record bytes out input len backing
  exact ⟨_, matches_drive (call_read_prefix r body cursor output room) ok, same⟩

end RegScript.RVPrefix
