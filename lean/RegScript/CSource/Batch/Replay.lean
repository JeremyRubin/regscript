import RegScript.CSource.Batch.Age
import RegScript.CSource.Batch.Memory
import RegScript.BatchProjection
import RegScript.BankTable

namespace RegScript.CSource.BatchCursor
open ReleaseBatch CellWrite BankMemmove

/-- Concrete rs_deque_peek can only return live entries of an admitted bank. -/
theorem peek_bound (t : DeclaredBanks.Table) (valid : t.valid) (id age : Nat) (v : Bytes)
    (hit : t.peek id age = some v) : age < 2^32 := by
  unfold DeclaredBanks.Table.peek at hit
  cases found : t.banks[id]? with
  | none => simp [found] at hit
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,found⟩
    have cap := valid.2.2 d member
    have count : d.count ≤ d.shape.capacity := (valid.1 d member).1.2.1
    simp only [found,bind,Option.bind_some,DeclaredBanks.peek,DeclaredBanks.Descriptor.resident] at hit
    by_cases live : age < d.count
    · omega
    · simp [live] at hit

abbrev Loader (σ : Type) := Nat → σ → Arg → Option σ

def arguments (transfer : Loader σ) (count : Nat) (wire : Bytes) :
    Nat → Nat → Reader → σ → Option (Reader × σ)
  | 0,_,r,s => some (r,s)
  | n+1,dest,r,s => do
    let (a,next) ← BatchRead.argument count wire r
    let s ← transfer dest s (BatchAge.asWord a)
    arguments transfer count wire n (dest+1) next s

/-- Every argument sees the machine left by the previous argument,
including the new age of any cursor that it moved. -/
theorem arguments_bind (e : Effects σ) (banks : Bytes) {wire : Bytes} {r : Reader}
    {sizeMax : Nat} (live : r.Live wire sizeMax) (n dest : Nat) (s : σ)
    {f : Reader × σ → Option α} {g : Bytes × σ → Option α}
    (step : ∀ next t, Reader.Live next wire sizeMax →
      f (next,t) = g (next.unread wire,t)) :
    (arguments (load e banks) banks.length wire n dest r s >>= f) =
      (wireArgs e banks n dest (r.unread wire) s >>= g) := by
  induction n generalizing r dest s with
  | zero => exact step r s live
  | succ n ih =>
    simp only [arguments,wireArgs,bind,Option.bind_assoc]
    apply BatchAge.argument_bind live
    intro a next valid
    dsimp only
    cases load e banks dest s (BatchAge.asWord a) with
    | none => rfl
    | some t => exact ih valid (dest+1) t

def visit (e : Effects σ) (transfer : Loader σ) (arities : Bytes) (count : Nat) (wire : Bytes) :
    Nat → Reader → σ → Option (σ × Bytes)
  | 0,_,_ => none
  | fuel+1,r,s => do
    let (id,tail) ← Reader.byte? wire r
    if id = 255 then return (s,tail.unread wire)
    let arity ← arities[id.toNat]?
    let paid ← e.debit 1 s
    let (next,s) ← arguments transfer count wire arity.toNat 0 tail (e.dispatch paid)
    let s ← e.call id.toNat s
    visit e transfer arities count wire fuel next s

private theorem visit_step (e : Effects σ) (arities banks : Bytes) (fuel : Nat) (wire : Bytes) (s : σ) :
    wireVisit e arities banks (fuel+1) wire s = (do
      let (id,tail) ← (match wire with | [] => none | id::tail => some (id,tail))
      if id = 255 then return (s,tail)
      let arity ← arities[id.toNat]?
      let paid ← e.debit 1 s
      let (next,s) ← wireArgs e banks arity.toNat 0 tail (e.dispatch paid)
      let s ← e.call id.toNat s
      wireVisit e arities banks fuel next s) := by
  cases wire <;> rfl

theorem visit_eq (e : Effects σ) (arities banks : Bytes) {wire : Bytes} {r : Reader}
    {sizeMax : Nat} (live : r.Live wire sizeMax) (fuel : Nat) (s : σ) :
    visit e (load e banks) arities banks.length wire fuel r s =
      wireVisit e arities banks fuel (r.unread wire) s := by
  induction fuel generalizing r s with
  | zero => cases r.unread wire <;> rfl
  | succ fuel ih =>
    rw [visit,visit_step]
    apply Reader.byte_bind live
    intro id tail valid
    dsimp only
    split
    · rfl
    cases arities[id.toNat]? with
    | none => rfl
    | some arity =>
      cases e.debit 1 s with
      | none => rfl
      | some paid =>
        simp only [bind,Option.bind_some]
        apply arguments_bind e banks valid
        intro next t ok
        dsimp only
        cases e.call id.toNat t with
        | none => rfl
        | some u => exact ih ok u

/-- Replay uses the existing machine and stops on a record terminator.
Neither entry nor exit reinitializes program-wide cursors. -/
def replay (e : Effects σ) (transfer : Loader σ) (arities : Bytes) (count : Nat)
    (wire : Bytes) (s : σ) :=
  visit e transfer arities count wire wire.length (Reader.start wire) s

theorem replay_eq (e : Effects σ) (arities banks wire : Bytes) (s : σ) :
    replay e (load e banks) arities banks.length wire s = ReleaseBatch.replay e arities banks wire s := by
  rw [replay,visit_eq e arities banks (Reader.start_live wire),Reader.start_unread]
  rfl

end RegScript.CSource.BatchCursor
