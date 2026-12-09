import RegScript.CSourceExecState

namespace RegScript.CSource.PolicyExec
open VM CellWrite MixedExec

/-- Postcondition shared by policy continuations. It includes the precise
program suffix and the ownership needed to execute the next instruction. -/
def Post (e : Env σ) (tail : Bytes) (sizeMax budget : Nat) (next : State σ) (vm : Machine) :=
  next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧ view e next = vm

theorem relBind {o : Option α} {p : Option β} {r : α → β → Prop} {t : γ → δ → Prop}
    (eq : Option.Rel r o p) (a : α → Option γ) (b : β → Option δ)
    (next : ∀ x y, r x y → Option.Rel t (a x) (b y)) :
    Option.Rel t (o.bind a) (p.bind b) := by
  cases eq with
  | none => exact .none
  | some h => exact next _ _ h

private theorem source_length {st : Machine} (bound : ∀ r, (st.registers r).length ≤ 520)
    {ord : Option Nat} {sel : UInt8} {v : Bytes} (source : st.source ord sel = some v) :
    v.length ≤ 520 := by
  simp only [Machine.source] at source
  split at source
  · cases source; exact bound _
  split at source
  · cases source; simp
  split at source
  · rename_i h
    cases source
    simp
    omega
  split at source
  · cases ord <;> cases source
    simp
  contradiction

def withOperand (fetch : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (k : Operand.Borrow → State σ → Option α) : Option α :=
  let (v, code) := Operand.call fetch e.layout s.cells.memory ord e.program s.code
  v.bind fun value => k value {s with code}

/-- Short-circuiting rs_operand consumes the selector before calling its
continuation. The register span may alias a later write destination. -/
theorem withOperand_eq (fetch : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (sized : Operand.Sized e.d) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    {sel : UInt8} {tail : Bytes} (wire : s.code.unread e.program = sel :: tail)
    (k : Operand.Borrow → State σ → Option α) (k' : Bytes → Option β) (rel : α → β → Prop)
    (next : ∀ (code : Reader) (v : Operand.Borrow) (bs : Bytes), code.unread e.program = tail → Valid e {s with code} sizeMax budget →
      v.valid s.cells.memory → v.bytes s.cells.memory = bs → bs.length ≤ 520 →
      Option.Rel rel (k v {s with code}) (k' bs)) :
    Option.Rel rel (withOperand fetch e s ord k)
      (((view e s).source (ord.map UInt8.toNat) sel).bind k') := by
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  have read := Operand.call_eq fetch e.d sized e.layout s.cells free owns resident
    {s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat} ord e.program s.code rc
  unfold withOperand
  rcases called : Operand.call fetch e.layout s.cells.memory ord e.program s.code with ⟨v, code⟩
  rw [called, wire] at read
  obtain ⟨live, unread, eq⟩ := read
  change Option.Rel _ v ((view e s).source (ord.map UInt8.toNat) sel) at eq
  cases src : (view e s).source (ord.map UInt8.toNat) sel with
  | none =>
    rw [src] at eq
    cases eq
    exact .none
  | some bytes =>
    rw [src] at eq
    cases eq with
    | some h =>
      exact next code _ bytes unread ⟨live, rs, ⟨_, owns⟩, resident, balance, agrees⟩ h.1 h.2
        (source_length owns.named src)

def pay (n : Nat) (w : Charge.Work) : Option Charge.Work := do
  let (ok, paid) ← Charge.debit n w
  if ok then some paid else none

/-- The C debit returns the paid counters to its continuation. -/
theorem pay_eq (e : Env σ) (s : State σ) (n : Nat) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) :
    Option.Rel (fun w vm => Valid e {s with work := w} sizeMax budget ∧
      view e {s with work := w} = vm) (pay n s.work) ((view e s).debit n) := by
  obtain ⟨rc, rs, own, resident, balance, agrees⟩ := good
  by_cases funded : n ≤ s.work.remaining.toNat
  · obtain ⟨paid, out, spent, rem⟩ := Charge.debit_accounting s.work n (by omega) funded
    unfold pay Machine.debit
    change Option.Rel _ _ (if n ≤ s.work.remaining.toNat then _ else _)
    rw [if_pos funded, out]
    exact .some ⟨⟨rc, rs, own, resident, by change paid.spent.toNat + paid.remaining.toNat = budget; omega,
      agrees⟩, by simp [view, BaseExec.machine, Native.Store.view, rem]⟩
  · have insufficient := Nat.lt_of_not_ge funded
    unfold pay Machine.debit
    change Option.Rel _ _ (if n ≤ s.work.remaining.toNat then _ else _)
    rw [if_neg funded, Charge.debit_eq, if_pos insufficient]
    exact .none

def borrowLen : Operand.Borrow → Nat
  | .cell span => span.len
  | .array _ _ n => n

theorem borrowLen_eq {m : Memory σ} {v : Operand.Borrow} (live : v.valid m) :
    borrowLen v = (v.bytes m).length := by
  cases v with
  | cell span =>
    cases ptr : span.data with
    | none => simpa [borrowLen, Operand.Borrow.bytes, Span.bytes, ptr] using
        (show span.len = 0 by simpa [Operand.Borrow.valid, Span.valid, ptr] using live)
    | some p => simp [borrowLen, Operand.Borrow.bytes, Span.bytes, ptr, readBytes]
  | array bs offset n =>
    change offset + n ≤ bs.length at live
    simp [borrowLen, Operand.Borrow.bytes]
    omega

/-- Pass the original register span to rs_write_value so overlapping
source and destination follow the physical memmove path. -/
def writeBorrow (e : Env σ) (s : State σ) (dst : Nat) (value : Operand.Borrow) : Option (State σ) :=
  (match value with
   | .cell span => (Dest.call e.p e.layout s.cells dst span).bind fun (ok, next) =>
       if ok then some next else none
   | .array bs offset n => BorrowedWrite.writeSpan e.p e.layout s.cells dst bs ⟨some offset, n⟩).map
    fun cells => {s with cells}

theorem writeBorrow_eq (e : Env σ) (s : State σ) (dst : Nat) (v : Operand.Borrow)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (input : v.valid s.cells.memory) :
    Option.Rel (Post e (s.code.unread e.program) sizeMax budget) (writeBorrow e s dst v)
      ((view e s).write dst (v.bytes s.cells.memory)) := by
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  let base := {s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat}
  cases v with
  | cell span =>
    change Option.Rel _ _ ((view e s).write dst (span.bytes s.cells.memory))
    rw [show (view e s).write dst _ = _ from
      (Dest.write_eq e.p e.d e.layout s.cells base dst span free owns resident input).symm]
    simp only [writeBorrow]
    cases op : Dest.call e.p e.layout s.cells dst span with
    | none => exact .none
    | some pair =>
      rcases pair with ⟨ok, cells⟩
      cases ok with
      | false => exact .none
      | true =>
        obtain ⟨owned, res⟩ := Dest.preserves (v := span) owns resident input op
        exact .some ⟨rfl, ⟨rc, rs, ⟨_, owned⟩, res, balance, agrees⟩, rfl⟩
  | array bs offset n =>
    change Option.Rel _ _ ((view e s).write dst (BorrowedWrite.contents bs ⟨some offset,n⟩))
    rw [show (view e s).write dst _ = _ from
      (BorrowedWrite.writeSpan_eq e.p e.d e.layout s.cells free owns resident base dst bs
        ⟨some offset, n⟩ input).symm]
    simp only [writeBorrow]
    cases op : BorrowedWrite.writeSpan e.p e.layout s.cells dst bs ⟨some offset,n⟩ with
    | none => exact .none
    | some cells =>
      obtain ⟨owned, res⟩ := BorrowedWrite.preserves (bs := bs) (v := ⟨some offset, n⟩) owns resident input op
      exact .some ⟨rfl, ⟨rc, rs, ⟨_, owned⟩, res, balance, agrees⟩, rfl⟩

end RegScript.CSource.PolicyExec
