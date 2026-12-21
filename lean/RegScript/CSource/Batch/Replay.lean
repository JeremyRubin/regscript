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

def Bounded (e : Effects σ) := ∀ id age s v, e.peek id age s = some v → age < 2^32

def load (e : Effects σ) (o : Order) (p : Pointer) (banks : Bytes) (dest : Nat)
    (m : Memory) (st : σ) (a : Arg) : Option (Memory × σ) := do
  let (value, mem) : Bytes × Memory ← match a with
    | .literal v => some (v,m)
    | .fromBank slot n => do
      let id ← banks[slot]?
      let age ← BatchAge.distance (get o m p slot) n.toUInt32
      let v ← e.peek id.toNat age st
      pure (v,put o m p slot age.toUInt32)
  let paid ← e.debit (1+(value.length+7)/8) st
  return (mem,← e.write dest value paid)

def snapshot (o : Order) (p : Pointer) (count : Nat) (s : Memory × σ) :=
  (image o s.1 p count,s.2)

theorem load_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer) (banks : Bytes)
    (dest : Nat) (m : Memory) (s : σ) (a : Arg) :
    (load e o p banks dest m s a).map (snapshot o p banks.length) =
      ReleaseBatch.load e banks dest (image o m p banks.length) s (BatchAge.asWord a) := by
  have save (v : Bytes) (next : Memory) :
      (((e.debit (1+(v.length+7)/8) s).bind fun paid =>
        (e.write dest v paid).map (next,·)).map (snapshot o p banks.length)) =
       ((e.debit (1+(v.length+7)/8) s).bind fun paid =>
        (e.write dest v paid).map (image o next p banks.length,·)) := by
    cases e.debit (1+(v.length+7)/8) s with
    | none => rfl
    | some paid => simp only [Option.bind_some]; cases e.write dest v paid <;> rfl
  cases a with
  | literal v => simpa [load,BatchAge.asWord,ReleaseBatch.load,Option.map_eq_bind,Function.comp_def,bind,pure] using save v m
  | fromBank slot n =>
    cases h : banks[slot]? with
    | none => simp [load,BatchAge.asWord,ReleaseBatch.load,h]
    | some id =>
      have lt := (List.getElem_of_getElem? h).1
      let age := nextAge (get o m p slot).toNat n.toUInt32.toNat
      simp only [load,BatchAge.distance_eq,BatchAge.asWord,ReleaseBatch.load,h,image_slot _ _ _ _ _ lt,bind,Option.bind_some]
      by_cases nonneg : 0 ≤ age
      · simp only [show 0 ≤ nextAge (get o m p slot).toNat n.toUInt32.toNat from nonneg,guard,if_true,pure,Option.bind_some]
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
      · unfold age at nonneg
        rw [if_neg nonneg,guard,if_neg nonneg]
        rfl

abbrev Loader (σ : Type) := Nat → Memory → σ → Arg → Option (Memory × σ)

def arguments (transfer : Loader σ) (count : Nat) (wire : Bytes) :
    Nat → Nat → Reader → Memory → σ → Option (Reader × Memory × σ)
  | 0,_,r,m,s => some (r,m,s)
  | n+1,dest,r,m,s => do
    let (a,next) ← BatchRead.argument count wire r
    let (m,s) ← transfer dest m s a
    arguments transfer count wire n (dest+1) next m s

/-- A continuation sees the same unread bytes and cursor ages after every
successful argument. Failed reads and effects never enter the continuation. -/
theorem arguments_bind (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer)
    (banks : Bytes) {wire : Bytes} {r : Reader} {sizeMax : Nat} (live : r.Live wire sizeMax)
    (n dest : Nat) (m : Memory) (s : σ)
    {f : Reader × Memory × σ → Option α} {g : Bytes × List Nat × σ → Option α}
    (step : ∀ next mem t, Reader.Live next wire sizeMax →
      f (next,mem,t) = g (next.unread wire,image o mem p banks.length,t)) :
    (arguments (load e o p banks) banks.length wire n dest r m s >>= f) =
      (wireArgs e banks n dest (r.unread wire) (image o m p banks.length) s >>= g) := by
  induction n generalizing r dest m s with
  | zero => exact step r m s live
  | succ n ih =>
    simp only [arguments,wireArgs,bind,Option.bind_assoc]
    apply BatchAge.argument_bind live
    intro a next valid
    dsimp only
    rw [← load_eq e bounds o p banks dest m s a]
    cases load e o p banks dest m s a with
    | none => rfl
    | some pair =>
      obtain ⟨mem,t⟩ := pair
      exact ih valid (dest+1) mem t

def visit (e : Effects σ) (transfer : Loader σ) (arities : Bytes) (count : Nat) (wire : Bytes)
    (ordinal : Nat) :
    Nat → Reader → Memory → σ → Option (Memory × σ)
  | fuel,r,m,s => do
    if r.pos ≥ r.len then return (m,s)
    let fuel+1 := fuel | none
    let (id,tail) ← Reader.word? wire r
    let arity ← arities[id]?
    let paid ← e.debit 1 s
    let (next,m,s) ← arguments transfer count wire arity.toNat 0 tail m (e.dispatch paid)
    let s ← e.call id ordinal s
    visit e transfer arities count wire ordinal fuel next m s

theorem visit_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer)
    (arities banks : Bytes) {wire : Bytes} {r : Reader} {sizeMax : Nat} (live : r.Live wire sizeMax)
    (ordinal fuel : Nat) (m : Memory) (s : σ) :
    (visit e (load e o p banks) arities banks.length wire ordinal fuel r m s).map Prod.snd =
      wireVisit e arities banks ordinal fuel (r.unread wire) (image o m p banks.length) s := by
  induction fuel generalizing r m s with
  | zero =>
    have len := Reader.unread_length live
    cases bs : r.unread wire <;> rw [bs] at len <;> simp at len
    · rw [visit,if_pos (by omega)] <;> first | rfl | simp
    · rw [visit,if_neg (by omega)] <;> first | rfl | simp
  | succ fuel ih =>
    have len := Reader.unread_length live
    cases bs : r.unread wire <;> rw [bs] at len <;> simp at len
    · rw [visit,if_pos (by omega)]; rfl
    · rw [visit,if_neg (by omega),wireVisit,← bs,Option.map_eq_bind]
      simp only [bind,Option.bind_assoc]
      apply Reader.u32_bind live
      intro id tail valid
      dsimp only
      cases arities[id]? with
      | none => rfl
      | some arity =>
        cases e.debit 1 s with
        | none => rfl
        | some paid =>
          simp only [Option.bind_some]
          apply arguments_bind e bounds o p banks valid
          intro next mem t ok
          dsimp only
          cases e.call id ordinal t with
          | none => rfl
          | some u => simpa only [Option.map_eq_bind,Option.bind_some] using ih ok mem u

/-- Thread the physical memory across records and visits. The explicit memset
only touches the slots selected by this particular BATCH. -/
def replay (e : Effects σ) (transfer : Loader σ) (p : Pointer) (arities : Bytes) (count : Nat)
    (wire : Bytes) (visits : Nat)
    (m : Memory) (s : σ) : Option (Memory × σ) := do
  let paid ← e.debit ((arities.length+count+7)/8) s
  (List.range visits).foldlM (fun (mem,t) ord => do
    let t ← e.debit ((4*count+7)/8) t
    visit e transfer arities count wire ord wire.length (Reader.start wire) (reset mem p count) t) (m,paid)

theorem replay_eq (e : Effects σ) (bounds : Bounded e) (o : Order) (p : Pointer)
    (arities banks wire : Bytes) (visits : Nat) (m : Memory) (s : σ) :
    (replay e (load e o p banks) p arities banks.length wire visits m s).map Prod.snd =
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
    | some u => simpa only [bind,Option.bind_some,reset_image,Reader.start_unread] using
        visit_eq e bounds o p arities banks (Reader.start_live wire) ord wire.length (reset mem p banks.length) u

end RegScript.CSource.BatchCursor
