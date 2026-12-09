import RegScript.CSourceDest
import RegScript.CSourceReader

namespace RegScript.CSource.BorrowedWrite
open VM CellWrite

/-- Block zero is an immutable C object distinct from the workspace.
Moving the workspace up by one preserves every offset and alias. -/
private def shift (p : Pointer) : Pointer := {p with block := p.block + 1}

private def joinedLayout (l : Layout) : Layout :=
  {l with payload := shift l.payload, overflow := fun j => shift (l.overflow j)}

private def withInput (q : Dest.State σ) (bs : Bytes) : Dest.State σ :=
  {q with memory := {q.memory with
    capacity := fun | 0 => bs.length | b+1 => q.memory.capacity b
    byte := fun p => match p.block with
      | 0 => bs[p.offset]?.getD 0
      | b+1 => q.memory.byte ⟨b, p.offset⟩}}

private def workspace (q : Dest.State σ) : Dest.State σ :=
  {q with memory := {q.memory with
    capacity := fun b => q.memory.capacity (b+1)
    byte := fun p => q.memory.byte (shift p)}}

private def borrow (v : CSource.Span) : CellWrite.Span :=
  ⟨v.data.map (fun offset => ⟨0, offset⟩), v.len⟩

def Live (bs : Bytes) (v : CSource.Span) : Prop :=
  match v.data with
  | none => v.len = 0
  | some offset => offset + v.len ≤ bs.length

def contents (bs : Bytes) (v : CSource.Span) :=
  (bs.drop (v.data.getD 0)).take v.len

private theorem address (l : Layout) (j : Nat) :
    (joinedLayout l).ptr j = shift (l.ptr j) := by
  by_cases h : l.resident j
  · have h' : (joinedLayout l).resident j := h
    simp only [Layout.ptr, if_pos h, if_pos h']
    rfl
  · have h' : ¬(joinedLayout l).resident j := h
    simp only [Layout.ptr, if_neg h, if_neg h']
    rfl

private theorem split_join (q : Dest.State σ) (bs : Bytes) :
    workspace (withInput q bs) = q := rfl

private theorem borrowed_bytes (q : Dest.State σ) (bs : Bytes)
    (v : CSource.Span) (h : Live bs v) :
    (borrow v).bytes (withInput q bs).memory = contents bs v := by
  rcases v with ⟨_ | off, n⟩
  · change n = 0 at h
    simp [h, borrow, CellWrite.Span.bytes, contents]
  · change off + n ≤ bs.length at h
    have fit : n ≤ bs.length - off := by omega
    apply List.ext_getElem
    · simp [borrow, CellWrite.Span.bytes, readBytes, contents, Nat.min_eq_left fit]
    · intro i hi hj
      have inside : i < n := by simpa [borrow, CellWrite.Span.bytes, readBytes] using hi
      have inInput : off + i < bs.length := by omega
      simp [borrow, CellWrite.Span.bytes, readBytes, withInput, Pointer.add, contents, inInput]

private theorem observe_eq (d : Decoder σ) (l : Layout) (q : Dest.State σ) :
    Dest.observe d (joinedLayout l) q = Dest.observe d l (workspace q) := by
  have slot (i : Nat) :
      slotValue d (joinedLayout l) q.memory i =
        slotValue d l (workspace q).memory i := by
    simp only [slotValue, address]
    rfl
  simp [Dest.observe, slot, workspace]

private theorem resident {l : Layout} {q : Dest.State σ}
    (h : Dest.Resident l q.memory) (bs : Bytes) :
    Dest.Resident (joinedLayout l) (withInput q bs).memory := by
  refine ⟨h.width, h.slots, ?_⟩
  intro i hi
  rw [address]
  exact h.backing i hi

private theorem valid {q : Dest.State σ} {bs : Bytes} {v : CSource.Span}
    (h : Live bs v) : (borrow v).valid (withInput q bs).memory := by
  rcases v with ⟨_ | off, n⟩ <;> exact h

/-- Pass the original borrowed pointer and length to rs_write_value. The
input may start in the middle of its allocation or be a null empty span. -/
def writeSpan (p : Providers σ) (l : Layout) (q : Dest.State σ) (dst : Nat)
    (bs : Bytes) (v : CSource.Span) : Option (Dest.State σ) := do
  let (ok, next) ← Dest.call p (joinedLayout l) (withInput q bs) dst (borrow v)
  if ok then some (workspace next) else none

theorem writeSpan_eq (p : Providers σ) (d : Decoder σ) (l : Layout)
    (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) (vm : Machine) (dst : Nat) (bs : Bytes)
    (v : CSource.Span) (input : Live bs v) :
    (writeSpan p l q dst bs v).map (fun n => (Dest.observe d l n).view vm) =
      ((Dest.observe d l q).view vm).write dst (contents bs v) := by
  have eq := Dest.write_eq p d (joinedLayout l) (withInput q bs) vm dst
    (borrow v) free (by simpa [observe_eq, split_join] using owns) (resident live bs) (valid input)
  rw [observe_eq, split_join, borrowed_bytes q bs v input] at eq
  rw [← eq]
  unfold writeSpan
  cases Dest.call p (joinedLayout l) (withInput q bs) dst (borrow v) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ok, next⟩
    cases ok <;> simp [observe_eq]

theorem preserves {p : Providers σ} {d : Decoder σ} {l : Layout} {q next : Dest.State σ}
    {free : List Nat} (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) {dst : Nat} {bs : Bytes} {v : CSource.Span}
    (input : Live bs v) (success : writeSpan p l q dst bs v = some next) :
    (Dest.observe d l next).Valid (if dst = 15 then free.tail else free) ∧
      Dest.Resident l next.memory := by
  unfold writeSpan at success
  cases called : Dest.call p (joinedLayout l) (withInput q bs) dst (borrow v) with
  | none => simp [called] at success
  | some pair =>
    rcases pair with ⟨ok, state⟩
    cases ok <;> simp only [called, bind, Option.bind_some, Bool.false_eq_true, if_false,
      reduceCtorEq, if_true, Option.some.injEq] at success
    subst next
    obtain ⟨owned, ready⟩ := Dest.preserves
      (show (Dest.observe d (joinedLayout l) (withInput q bs)).Valid free by
        simpa [observe_eq, split_join] using owns)
      (resident live bs) (valid input) called
    refine ⟨by rwa [observe_eq] at owned, ready.width, ready.slots, ?_⟩
    intro i hi
    have capacity := ready.backing i hi
    rwa [address] at capacity

/-- Push a borrowed slice of a separate input object through the same
physical allocator and cell writer used for a resident operand. -/
def pushSpan (p : Providers σ) (l : Layout) (q : Dest.State σ) (alt : Bool)
    (bs : Bytes) (v : CSource.Span) : Option (Dest.State σ) := do
  let (ok, next) ← Dest.push p (joinedLayout l) (withInput q bs) alt (borrow v)
  if ok then some (workspace next) else none

theorem pushSpan_eq (p : Providers σ) (d : Decoder σ) (l : Layout) (q : Dest.State σ)
    (alt : Bool) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (res : Dest.Resident l q.memory) (bs : Bytes) (v : CSource.Span) (input : Live bs v)
    (short : v.len ≤ 520) (room : q.mainCount.toNat + q.altCount.toNat < 1000) :
    ∃ next, pushSpan p l q alt bs v = some next ∧
      Dest.observe d l next = (Dest.observe d l q).push alt (contents bs v) ∧ Dest.Resident l next.memory := by
  obtain ⟨n, ran, store, backing⟩ := Dest.push_eq p d (joinedLayout l) (withInput q bs)
    alt (borrow v) free (by simpa [observe_eq, split_join] using owns)
    (resident res bs) (valid input) short room
  rw [observe_eq, observe_eq, split_join, borrowed_bytes q bs v input] at store
  refine ⟨workspace n, by simp [pushSpan, ran], store, backing.width, backing.slots, ?_⟩
  intro i hi
  have h := backing.backing i hi
  rwa [address] at h

theorem pushSpan_full (p : Providers σ) (l : Layout) (q : Dest.State σ) (alt : Bool)
    (bs : Bytes) (v : CSource.Span) (full : q.mainCount.toNat + q.altCount.toNat = 1000) :
    pushSpan p l q alt bs v = none := by
  simp [pushSpan, Dest.push_full p (joinedLayout l) (withInput q bs) alt (borrow v) full]

def write (p : Providers σ) (l : Layout) (q : Dest.State σ) (dst : Nat)
    (bs : Bytes) := writeSpan p l q dst bs ⟨some 0, bs.length⟩

theorem write_eq (p : Providers σ) (d : Decoder σ) (l : Layout)
    (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) (vm : Machine) (dst : Nat) (bs : Bytes) :
    (write p l q dst bs).map (fun n => (Dest.observe d l n).view vm) =
      ((Dest.observe d l q).view vm).write dst bs := by
  simpa [write, contents] using writeSpan_eq p d l q free owns live vm dst bs
    ⟨some 0, bs.length⟩ (by simp [Live])

end RegScript.CSource.BorrowedWrite
