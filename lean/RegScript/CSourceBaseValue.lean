import RegScript.CSourceExecState
import RegScript.CSourcePolicyRead
import RegScript.CSourceOperand

namespace RegScript.CSource.BaseValue
open VM CellWrite MixedExec

theorem advance {r : Reader} {mem : Bytes} {sizeMax : Nat} {b : UInt8} {bs : Bytes}
    (live : r.Live mem sizeMax) (wire : r.unread mem = b :: bs) :
    Reader.byte? mem r = some (b, r.skip 1) ∧
    (r.skip 1).Live mem sizeMax ∧ (r.skip 1).unread mem = bs := by
  refine ⟨by rw [PolicyRead.byte_step live, wire]; rfl, Reader.skip_live live ?_, ?_⟩
  · rw [← Reader.unread_length live, wire]; simp
  · rw [Reader.unread_skip, wire]; rfl

def source (e : Env σ) (s : State σ) (ord : Option UInt8) (sel : UInt8) :=
  (Operand.source e.fetch e.layout s.cells.memory ord sel).map (Operand.Borrow.bytes s.cells.memory)

theorem source_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (sel : UInt8)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    source e s ord sel = (view e s).source (ord.map UInt8.toNat) sel := by
  obtain ⟨_, _, ⟨free, owns⟩, resident, _⟩ := good
  have rel := Operand.source_eq e.fetch e.d e.sized e.layout s.cells free owns resident
    {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat,
                  stream := s.stream.unread e.witness} ord sel
  change Option.Rel _ _ ((view e s).source _ sel) at rel
  unfold source
  cases a : Operand.source e.fetch e.layout s.cells.memory ord sel <;> rw [a] at rel
  all_goals
    cases b : (view e s).source (ord.map UInt8.toNat) sel <;> rw [b] at rel
    all_goals first | rfl | cases rel
  exact congrArg some ‹_ ∧ _›.2

def operand (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (r : Reader) : Option (Bytes × Reader) :=
  let (v, next) := Operand.call f e.layout s.cells.memory ord e.program r
  v.map fun b => (b.bytes s.cells.memory, next)

theorem operand_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    {r : Reader} (live : r.Live e.program sizeMax) {sel : UInt8} {bs : Bytes}
    (wire : r.unread e.program = sel :: bs) :
    operand f e s ord r =
      ((view e s).source (ord.map UInt8.toNat) sel).map (fun bytes => (bytes, r.skip 1)) := by
  obtain ⟨_, _, ⟨free, owns⟩, resident, _⟩ := good
  have rel := Operand.source_eq f e.d sized e.layout s.cells free owns resident
    {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat,
                  stream := s.stream.unread e.witness} ord sel
  change Option.Rel _ _ ((view e s).source _ sel) at rel
  unfold operand Operand.call
  simp only [(advance live wire).1]
  change (Operand.source f e.layout s.cells.memory ord sel).map _ = _
  cases a : Operand.source f e.layout s.cells.memory ord sel <;> rw [a] at rel
  all_goals
    cases b : (view e s).source (ord.map UInt8.toNat) sel <;> rw [b] at rel
    all_goals first | rfl | cases rel
  simp [‹_ ∧ _›.2]

def pay (s : State σ) (cost : Nat) : Option (State σ) := do
  let (ok, paid) ← Charge.debit cost s.work
  guard ok
  return {s with work := paid}

theorem pay_eq (e : Env σ) (s : State σ) (cost : Nat)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32) :
    Option.Rel (fun paid vm => paid.code = s.code ∧ Valid e paid sizeMax budget ∧ view e paid = vm)
      (pay s cost) ((view e s).debit cost) := by
  obtain ⟨rc, rs, own, resident, balance, agrees⟩ := good
  by_cases funded : cost ≤ s.work.remaining.toNat
  · obtain ⟨paid, charged, spent, remaining⟩ :=
      Charge.debit_accounting s.work cost (by omega) funded
    change Option.Rel _ _ (if cost ≤ s.work.remaining.toNat then some _ else none)
    simp only [pay, charged, bind, Option.bind_some, guard, pure,
      ↓reduceIte, funded]
    refine .some ⟨rfl, ⟨rc, rs, own, resident, ?_, agrees⟩, ?_⟩
    · change paid.spent.toNat + paid.remaining.toNat = budget; omega
    · simp only [view, BaseExec.machine, remaining]; rfl
  · change Option.Rel _ _ (if cost ≤ s.work.remaining.toNat then some _ else none)
    simp [pay, Charge.debit_eq, Nat.lt_of_not_ge funded, funded, guard, failure]

def put (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (bs : Bytes) : Option (State σ) :=
  (BorrowedWrite.write e.p e.layout s.cells dst bs).map fun cells => {s with cells, code := r}

theorem put_eq (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (bs : Bytes)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (live : r.Live e.program sizeMax)
    {tail : Bytes} (wire : r.unread e.program = tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (put e s r dst bs) ((view e s).write dst bs) := by
  obtain ⟨_, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  have eq := BorrowedWrite.write_eq e.p e.d e.layout s.cells free owns resident
    {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat,
                  stream := s.stream.unread e.witness} dst bs
  change Option.map _ _ = (view e s).write dst bs at eq
  rw [← eq]
  unfold put
  cases h : BorrowedWrite.write e.p e.layout s.cells dst bs with
  | none => exact .none
  | some n =>
    have input : BorrowedWrite.Live bs ⟨some 0, bs.length⟩ := by simp [BorrowedWrite.Live]
    obtain ⟨owned, res⟩ := BorrowedWrite.preserves owns resident input h
    exact .some ⟨wire, ⟨live, rs, ⟨_, owned⟩, res, balance, agrees⟩, rfl⟩

end RegScript.CSource.BaseValue
