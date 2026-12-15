import RegScript.BankIsolation

namespace RegScript.CSource.DeclaredBanks
open BankStorage

/-- A failed operation publishes no descriptor or arena change. -/
def Table.update (t : Table) (id : Nat) (op : Descriptor → Resident → Option (α × Resident)) :
    Option (α × Table) := do
  let d ← t.banks[id]?
  let (v,r) ← op d (d.resident t.arena)
  return (v,t.publish id r d)

def updateView (bs : List ReleaseMachine.Bank) (id : Nat)
    (op : ReleaseMachine.Bank → Option (α × List Bytes)) : Option (α × List ReleaseMachine.Bank) := do
  let bank ← bs[id]?
  let (v,values) ← op bank
  return (v,bs.set id {bank with values})

private theorem update_eq (t : Table) (id : Nat) (valid : t.valid)
    (op : Descriptor → Resident → Option (α × Resident))
    (spec : ReleaseMachine.Bank → Option (α × List Bytes))
    (localEq : ∀ d, t.banks[id]? = some d →
      (op d (d.resident t.arena)).map (fun (v,r) => (v,(r.view d.offset d.shape).view d.shape)) =
        spec (d.view t.arena))
    (stays : ∀ d v r, t.banks[id]? = some d → op d (d.resident t.arena) = some (v,r) →
      Framed d t.arena r.arena) :
    (t.update id op).map (fun (v,next) => (v,next.view)) = updateView t.view id spec := by
  unfold Table.update updateView
  simp only [Table.view,List.getElem?_map]
  cases found : t.banks[id]? with
  | none => rfl
  | some d =>
    simp only [bind,Option.map_some,Option.bind_some]
    rw [← localEq d found]
    cases out : op d (d.resident t.arena) with
    | none => rfl
    | some pair =>
      obtain ⟨v,r⟩ := pair
      simp only [pure,Option.bind_some,Option.map_some]
      exact congrArg (fun banks => some (v,banks)) (publish_eq _ _ _ _ found valid (stays d v r found out))

private theorem selectedGood (t : Table) {id : Nat} {d : Descriptor}
    (valid : t.valid) (found : t.banks[id]? = some d) :
    (d.ring t.arena).valid d.shape ∧ (d.ring t.arena).sane d.shape :=
  valid.1 d (List.mem_iff_getElem?.mpr ⟨id,found⟩)

def Table.peek (t : Table) (id age : Nat) : Option Bytes := do
  let d ← t.banks[id]?
  DeclaredBanks.peek (d.resident t.arena) d.offset d.shape age

theorem table_peek (t : Table) (id age : Nat) (valid : t.valid) :
    t.peek id age = t.view[id]?.bind (fun b => BankStorage.peek b.values age) := by
  simp only [Table.peek,Table.view,List.getElem?_map]
  cases f : t.banks[id]? with
  | none => rfl
  | some d => exact peek_eq _ _ _ _ (selectedGood _ valid f).2

private def insert (ow : Bool) (v : Bytes) (d : Descriptor) (r : Resident) :=
  (push r d.offset d.shape ow v).map ((),·)

def Table.push (t : Table) (id : Nat) (ow : Bool) (v : Bytes) :=
  t.update id (insert ow v)

private theorem insert_framed (t : Table) (d : Descriptor) (r : Resident) (ow : Bool)
    (v : Bytes) (bounds : (d.ring t.arena).valid d.shape)
    (ok : push (d.resident t.arena) d.offset d.shape ow v = some r) :
    Framed d t.arena r.arena := by
  unfold push at ok
  simp only [guard,bind,pure] at ok
  split at ok
  · simp only [Option.bind_some] at ok
    split at ok <;> cases ok <;> exact replace_framed _ _ _ _ (Deque.index_lt bounds.1 bounds.2.1)
  · cases ok

theorem table_push (t : Table) (id : Nat) (ow : Bool) (v : Bytes) (valid : t.valid) :
    (t.push id ow v).map (fun (u,next) => (u,next.view)) =
      updateView t.view id (fun b => (BankStorage.push b.shape ow v b.values).map ((),·)) := by
  apply update_eq _ _ valid
  · intro d f
    dsimp only [Descriptor.view, Descriptor.ring]
    rw [← push_list (d.resident t.arena) d.offset d.shape ow v (selectedGood _ valid f).1]
    simp [insert,Function.comp_def]
  · intro d u r f ok
    obtain ⟨next,h,h'⟩ := Option.map_eq_some_iff.mp ok
    cases h'
    exact insert_framed _ _ _ _ _ (selectedGood _ valid f).1 h

def Table.pop (t : Table) (id : Nat) (front : Bool) :=
  t.update id fun d r => DeclaredBanks.pop r d.offset d.shape front

theorem table_pop (t : Table) (id : Nat) (front : Bool) (valid : t.valid) :
    (t.pop id front).map (fun (v,next) => (v,next.view)) =
      updateView t.view id (fun b => BankStorage.pop b.values front) := by
  apply update_eq _ _ valid
  · intro d f
    have good := selectedGood _ valid f
    exact pop_eq _ _ _ _ good.2 good.1
  · intro d v r _ ok
    unfold pop at ok
    simp only [guard,bind,pure] at ok
    split at ok
    · cases ok
      exact fun _ _ => rfl
    · cases ok

def Table.takeAt (t : Table) (id age : Nat) :=
  t.update id fun d r => DeclaredBanks.takeAt r d.offset d.shape age

theorem table_takeAt (t : Table) (id age : Nat) (valid : t.valid) :
    (t.takeAt id age).map (fun (v,next) => (v,next.view)) =
      updateView t.view id (fun b => (BankStorage.peek b.values age).map
        (fun v => (v,b.values.eraseIdx (b.values.length-1-age)))) := by
  apply update_eq _ _ valid
  · intro d f
    have good := selectedGood _ valid f
    simpa [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view] using
      takeAt_eq (d.resident t.arena) d.offset d.shape age good.2 good.1
  · intro d v r f ok
    have good := (selectedGood _ valid f).1
    have count : d.count ≤ d.shape.capacity := good.2.1
    unfold takeAt peek at ok
    split at ok
    · rename_i live
      change age < d.count at live
      cases ok
      exact move_framed _ _ _ _ good.1 (by dsimp [Descriptor.resident]; omega)
    · cases ok

private theorem update_valid (t : Table) (id : Nat) (valid : t.valid)
    (op : Descriptor → Resident → Option (α × Resident))
    (preserves : ∀ d v r, t.banks[id]? = some d → op d (d.resident t.arena) = some (v,r) →
      Framed d t.arena r.arena ∧ (r.view d.offset d.shape).valid d.shape ∧
        (r.view d.offset d.shape).sane d.shape)
    {v : α} {next : Table} (ok : t.update id op = some (v,next)) : next.valid := by
  unfold Table.update at ok
  cases f : t.banks[id]? with
  | none => simp [f] at ok
  | some d =>
    simp only [f,bind,Option.bind_some] at ok
    cases out : op d (d.resident t.arena) with
    | none => simp [out] at ok
    | some pair =>
      obtain ⟨v',r⟩ := pair
      simp only [out,Option.bind_some,pure,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,rfl⟩ := ok
      obtain ⟨frame,good,sane⟩ := preserves d v' r f out
      exact publish_valid t id r d f valid frame good sane

theorem table_push_valid (t : Table) (id : Nat) (ow : Bool) (v : Bytes)
    (valid : t.valid) {u : Unit} {next : Table} (ok : t.push id ow v = some (u,next)) :
    next.valid := by
  apply update_valid t id valid _ _ ok
  intro d u r found stored
  obtain ⟨after,h,h'⟩ := Option.map_eq_some_iff.mp stored
  cases h'
  obtain ⟨bounds,sane⟩ := selectedGood _ valid found
  have ring := push_ring (d.resident t.arena) d.offset d.shape ow v
  rw [h,Option.map_some] at ring
  exact ⟨insert_framed _ _ _ _ _ bounds h, push_valid bounds ring.symm, sane_push sane bounds ring.symm⟩

private theorem pop_keeps {xs ys : List Bytes} {front : Bool} {v : Bytes}
    (ok : BankStorage.pop xs front = some (v,ys)) : ∀ x ∈ ys, x ∈ xs := by
  cases front with
  | false =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq; exact xs.dropLast_sublist.subset
  | true =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq; exact fun _ mem => List.mem_of_mem_drop mem

theorem table_pop_valid (t : Table) (id : Nat) (front : Bool)
    (valid : t.valid) {v : Bytes} {next : Table} (ok : t.pop id front = some (v,next)) :
    next.valid := by
  apply update_valid t id valid _ _ ok
  intro d v r found out
  obtain ⟨bounds,sane⟩ := selectedGood _ valid found
  have logical := pop_eq (d.resident t.arena) d.offset d.shape front sane bounds
  rw [out,Option.map_some] at logical
  have sane' : (r.view d.offset d.shape).sane d.shape :=
    fun x hx => sane x (pop_keeps logical.symm x hx)
  refine ⟨?_,?_,sane'⟩
  all_goals
    unfold pop at out
    simp only [guard,bind,pure] at out
    split at out
    · cases out
      first
      | exact fun _ _ => rfl
      | cases front
        · exact ⟨bounds.1,Nat.le_trans (Nat.sub_le ..) bounds.2.1,bounds.2.2⟩
        · exact ⟨Deque.index_lt bounds.1 (by have := bounds.1; omega),
            Nat.le_trans (Nat.sub_le ..) bounds.2.1,bounds.2.2⟩
    · cases out

theorem table_takeAt_valid (t : Table) (id age : Nat) (valid : t.valid)
    {v : Bytes} {next : Table} (ok : t.takeAt id age = some (v,next)) : next.valid := by
  apply update_valid t id valid _ _ ok
  intro d v r found out
  obtain ⟨bounds,sane⟩ := selectedGood _ valid found
  have logical := takeAt_eq (d.resident t.arena) d.offset d.shape age sane bounds
  rw [out,Option.map_some] at logical
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp logical.symm
  have left := congrArg Prod.snd eq
  dsimp only at left
  have sane' : (r.view d.offset d.shape).sane d.shape := by
    intro x hx
    rw [←left] at hx
    exact sane x (List.mem_of_mem_eraseIdx hx)
  refine ⟨?_,?_,sane'⟩
  all_goals
    unfold takeAt peek at out
    split at out
    · rename_i live
      change age < d.count at live
      cases out
      first | exact ⟨bounds.1,Nat.le_trans (Nat.sub_le ..) bounds.2.1,bounds.2.2⟩
            | exact move_framed _ _ _ _ bounds.1 (by have count : d.count ≤ d.shape.capacity := bounds.2.1; dsimp [Descriptor.resident]; omega)
    · cases out

end RegScript.CSource.DeclaredBanks
