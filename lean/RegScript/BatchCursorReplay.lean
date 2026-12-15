import RegScript.BatchCursorMemory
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

def Bounded (e : Effects σ) := ∀ id age s v, e.peek id age s = some v → age < 2^32

def load (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (dest : Nat)
    (m : Memory) (st : σ) (a : Arg) : Option (Memory × σ) := do
  let (value, mem) : Bytes × Memory ← match a with
    | .literal v => some (v,m)
    | .fromBank slot n => do
      let id ← banks[slot]?
      let age := nextAge (get o m p slot).toNat n
      guard (0 ≤ age)
      let v ← e.peek id.toNat age.toNat st
      pure (v,put o m p slot age.toNat.toUInt32)
  let paid ← e.debit (1+(value.length+7)/8) st
  return (mem,← e.write dest value paid)

def snapshot (o : Order) (p : Pointer) (count : Nat) (s : Memory × σ) :=
  (image o s.1 p count,s.2)

theorem load_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer) (banks : Bytes)
    (dest : Nat) (m : Memory) (s : σ) (a : Arg) :
    (load e o p banks dest m s a).map (snapshot o p banks.length) =
      ReleaseBatch.load e banks dest (image o m p banks.length) s a := by
  have save (v : Bytes) (next : Memory) :
      (((e.debit (1+(v.length+7)/8) s).bind fun paid =>
        (e.write dest v paid).map (next,·)).map (snapshot o p banks.length)) =
       ((e.debit (1+(v.length+7)/8) s).bind fun paid =>
        (e.write dest v paid).map (image o next p banks.length,·)) := by
    cases e.debit (1+(v.length+7)/8) s with
    | none => rfl
    | some paid => simp only [Option.bind_some]; cases e.write dest v paid <;> rfl
  cases a with
  | literal v => simpa [load,ReleaseBatch.load,Option.map_eq_bind,Function.comp_def,bind,pure] using save v m
  | fromBank slot n =>
    cases h : banks[slot]? with
    | none => simp [load,ReleaseBatch.load,h]
    | some id =>
      have lt := (List.getElem_of_getElem? h).1
      let age := nextAge (get o m p slot).toNat n
      simp only [load,ReleaseBatch.load,h,image_slot _ _ _ _ _ lt,bind,Option.bind_some]
      by_cases nonneg : 0 ≤ age
      · simp only [show 0 ≤ nextAge (get o m p slot).toNat n from nonneg,guard,if_true,pure,Option.bind_some]
        cases hit : e.peek id.toNat age.toNat s with
        | none => rfl
        | some v =>
          have small := bounds _ _ _ _ hit
          have exactAge : age.toNat.toUInt32.toNat = age.toNat := by
            simp [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt small]
          have store := save v (put o m p slot age.toNat.toUInt32)
          rw [put_image,exactAge] at store
          simp only [Option.bind_some,Option.map_eq_bind,Function.comp_def] at store ⊢
          exact store
      · simp [guard,show ¬ 0 ≤ nextAge (get o m p slot).toNat n from nonneg,failure]

def arguments (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) :
    Nat → Nat → Bytes → Memory → σ → Option (Bytes × Memory × σ)
  | 0,_,wire,m,s => some (wire,m,s)
  | n+1,dest,wire,m,s => do
    let (a,rest) ← readArg banks.length wire
    let (m,s) ← load e o p banks dest m s a
    arguments e o p banks n (dest+1) rest m s

theorem arguments_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer) (banks : Bytes)
    (n dest : Nat) (wire : Bytes) (m : Memory) (s : σ) :
    (arguments e o p banks n dest wire m s).map (Projection.pair (snapshot o p banks.length)) =
      wireArgs e banks n dest wire (image o m p banks.length) s := by
  induction n generalizing dest wire m s with
  | zero => rfl
  | succ n ih =>
    simp only [arguments,wireArgs]
    cases readArg banks.length wire with
    | none => rfl
    | some val =>
      obtain ⟨a,rest⟩ := val
      exact Projection.bindMap (snapshot o p banks.length) _ (load_eq e bounds o p banks dest m s a)
        (fun (next,t) => ih (dest+1) rest next t)

def visit (e : Effects σ) (o : Order) (p : Pointer) (arities banks : Bytes) (ordinal : Nat) :
    Nat → Bytes → Memory → σ → Option (Memory × σ)
  | _,[],m,s => some (m,s)
  | 0,_::_,_,_ => none
  | fuel+1,b::rest,m,s => do
    let (id,tail) ← u32 (b::rest)
    let arity ← arities[id]?
    let paid ← e.debit 1 s
    let (next,m,s) ← arguments e o p banks arity.toNat 0 tail m (e.dispatch paid)
    let s ← e.call id ordinal s
    visit e o p arities banks ordinal fuel next m s

theorem visit_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer)
    (arities banks : Bytes) (ordinal fuel : Nat) (wire : Bytes) (m : Memory) (s : σ) :
    (visit e o p arities banks ordinal fuel wire m s).map Prod.snd =
      wireVisit e arities banks ordinal fuel wire (image o m p banks.length) s := by
  induction fuel generalizing wire m s with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b rest =>
      simp only [visit, wireVisit]
      cases u32 (b::rest) with
      | none => rfl
      | some val =>
        obtain ⟨id,tail⟩ := val
        simp only [bind,Option.bind_some]
        cases arities[id]? with
        | none => rfl
        | some arity =>
          simp only [Option.bind_some]
          cases e.debit 1 s with
          | none => rfl
          | some paid =>
            apply Projection.bindMap (Projection.pair (snapshot o p banks.length)) _
              (arguments_eq e bounds o p banks _ 0 tail m (e.dispatch paid))
            intro (next,mem,t)
            simp only [Projection.pair,snapshot]
            cases e.call id ordinal t with
            | none => rfl
            | some u => exact ih next mem u

/-- Thread the physical memory across records and visits. The explicit memset
only touches the slots selected by this particular BATCH. -/
def replay (e : Effects σ) (o : Order) (p : Pointer) (arities banks wire : Bytes) (visits : Nat)
    (m : Memory) (s : σ) : Option (Memory × σ) := do
  let paid ← e.debit ((arities.length+banks.length+7)/8) s
  (List.range visits).foldlM (fun (mem,t) ord => do
    let t ← e.debit ((4*banks.length+7)/8) t
    visit e o p arities banks ord wire.length wire (reset mem p banks.length) t) (m,paid)

theorem replay_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer)
    (arities banks wire : Bytes) (visits : Nat) (m : Memory) (s : σ) :
    (replay e o p arities banks wire visits m s).map Prod.snd =
      ReleaseBatch.replay e arities banks wire visits s := by
  unfold replay ReleaseBatch.replay
  cases e.debit ((arities.length+banks.length+7)/8) s with
  | none => rfl
  | some paid =>
    apply Projection.fold
    intro (mem,t) ord
    dsimp only
    cases e.debit ((4*banks.length+7)/8) t with
    | none => rfl
    | some u => simpa only [bind,Option.bind_some,reset_image] using
        visit_eq e bounds o p arities banks ord wire.length wire (reset mem p banks.length) u

end RegScript.CSource.BatchCursor
