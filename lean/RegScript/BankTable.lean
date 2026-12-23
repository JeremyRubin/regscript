import RegScript.BankFront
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

def insertValue (ow : Bool) (v : Bytes) (d : Descriptor) (r : Resident) :=
  (push r d.offset d.shape ow v).map ((),·)

def Table.push (t : Table) (id : Nat) (ow : Bool) (v : Bytes) :=
  t.update id (insertValue ow v)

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
    simp [insertValue,Function.comp_def]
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
        · exact ⟨Deque.index_lt (off := 1) bounds.1 (by have := bounds.1; omega),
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

/-- Replace a single live slot. The ring endpoints and its allocation stay
fixed, including when the selected age crosses physical slot zero. -/
def putAge (age : Nat) (x : Bytes) (d : Descriptor) (r : Resident) : Option (Unit × Resident) :=
  if age < r.count ∧ d.shape.accepts x then
    let ix := Deque.index r.first (r.count-1-age) d.shape.capacity
    let slot := put d.shape (project r.arena d.offset d.shape.stride ix) x
    some ((), {r with arena := replaceSlot r.arena d.offset d.shape.stride ix slot})
  else none

def Table.replace (t : Table) (id age : Nat) (x : Bytes) := t.update id (putAge age x)

private theorem putAge_view (d : Descriptor) (m : Arena) (age : Nat) (x : Bytes)
    (valid : (d.ring m).valid d.shape) :
    (putAge age x d (d.resident m)).map (fun (u,r) => (u,(r.view d.offset d.shape).view d.shape)) =
      if age < d.count ∧ d.shape.accepts x then
        some ((), ((d.ring m).view d.shape).set (d.count-1-age) x) else none := by
  by_cases ok : age < d.count ∧ d.shape.accepts x
  · let pos := d.count-1-age
    let ix := Deque.index d.first pos d.shape.capacity
    have cap : d.count ≤ d.shape.capacity := valid.2.1
    have atPos : pos < d.count := by dsimp [pos]; omega
    simp only [putAge,Descriptor.resident,ok,if_true,Option.map_some,Prod.mk.injEq,true_and,Option.some.injEq]
    apply List.ext_getElem
    · simp [Descriptor.ring,Descriptor.resident,Resident.view]
    · intro i hi _
      have live : i < d.count := by simpa [Resident.view] using hi
      simp only [List.getElem_set,get_view,Ring.atForward,Descriptor.ring,Descriptor.resident,Resident.view,put_eq]
      rw [store_refines m d.offset ix d.shape x ok.2]
      by_cases same : pos = i
      · subst i
        simp [ix,pos,Deque.write,read_write valid.2.2 ok.2]
      · have apart : Deque.index d.first i d.shape.capacity ≠ ix := by
          rcases Nat.lt_or_gt_of_ne (Ne.symm same) with lt|gt
          · exact Deque.index_ne lt (by omega)
          · exact Ne.symm (Deque.index_ne gt (by omega))
        simp only [Deque.write,if_neg apart]
        change _ = (if pos = i then x else _)
        rw [if_neg same]
  · simp [putAge,Descriptor.resident,ok]

private theorem putAge_framed (d : Descriptor) (m : Arena) (age : Nat) (x : Bytes)
    (valid : (d.ring m).valid d.shape) (ok : putAge age x d (d.resident m)=some (u,r)) :
    Framed d m r.arena := by
  unfold putAge at ok
  split at ok
  · cases ok
    exact replace_framed _ _ _ _ (Deque.index_lt valid.1 (by have h : d.count ≤ d.shape.capacity := valid.2.1; change d.count-1-age ≤ _; omega))
  · cases ok

theorem table_replace (t : Table) (id age : Nat) (x : Bytes) (valid : t.valid) :
    (t.replace id age x).map (fun (u,next) => (u,next.view)) =
      updateView t.view id (fun b => if age<b.values.length ∧ b.shape.accepts x then
        some ((),b.values.set (b.values.length-1-age) x) else none) := by
  apply update_eq _ _ valid
  · intro d h
    simpa [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view] using putAge_view d t.arena age x (selectedGood _ valid h).1
  · intro d u r h ok
    exact putAge_framed d t.arena age x (selectedGood _ valid h).1 ok

theorem table_replace_valid (t : Table) (id age : Nat) (x : Bytes) (valid : t.valid)
    (ok : t.replace id age x = some (u,next)) : next.valid := by
  apply update_valid t id valid _ _ ok
  intro d v r h stored
  obtain ⟨bounds,sane⟩ := selectedGood _ valid h
  refine ⟨putAge_framed _ _ _ _ bounds stored,?_,?_⟩
  · unfold putAge at stored
    split at stored <;> cases stored
    exact bounds
  · have obs := putAge_view d t.arena age x bounds
    rw [stored,Option.map_some] at obs
    by_cases accepted : age < d.count ∧ d.shape.accepts x
    · rw [if_pos accepted] at obs
      have values := congrArg Prod.snd (Option.some.inj obs)
      dsimp only at values
      intro y mem
      rw [values] at mem
      rcases List.mem_or_eq_of_mem_set mem with old|rfl
      · exact sane y old
      · exact accepted.2
    · rw [if_neg accepted] at obs; contradiction

def prepend (d : Descriptor) (r : Resident) (v : Bytes) : Resident :=
  let p := previous r.first d.shape.capacity
  let old := project r.arena d.offset d.shape.stride p
  ⟨replaceSlot r.arena d.offset d.shape.stride p (put d.shape old v),p,r.count+1⟩

private theorem prepend_ring (d : Descriptor) (r : Resident) (v : Bytes)
    (fits : d.shape.accepts v) :
    (prepend d r v).view d.offset d.shape = (r.view d.offset d.shape).prepend d.shape v := by
  simp only [prepend,Resident.view,Ring.prepend,put_eq,
    store_refines r.arena d.offset (previous r.first d.shape.capacity) d.shape v fits]

def Table.pushFront (t : Table) (id : Nat) (v : Bytes) :=
  t.update id fun d r =>
    if r.count < d.shape.capacity ∧ d.shape.accepts v then some ((),prepend d r v) else none

private theorem prepend_framed (t : Table) (d : Descriptor) (v : Bytes)
    (valid : (d.ring t.arena).valid d.shape) :
    Framed d t.arena (prepend d (d.resident t.arena) v).arena :=
  replace_framed _ _ _ _ (previous_lt valid.1)

theorem table_pushFront (t : Table) (id : Nat) (v : Bytes) (valid : t.valid) :
    (t.pushFront id v).map (fun (u,next) => (u,next.view)) =
      updateView t.view id (fun b => if b.values.length < b.shape.capacity ∧ b.shape.accepts v
        then some ((),v :: b.values) else none) := by
  apply update_eq _ _ valid
  · intro d found
    have good := (selectedGood _ valid found).1
    unfold Descriptor.ring at good
    have count : ((d.resident t.arena).view d.offset d.shape).count = (d.resident t.arena).count := rfl
    simp only [Descriptor.view,Descriptor.ring,length_view,count]
    split
    · rename_i accepted
      simp only [Option.map_some,prepend_ring _ _ _ accepted.2,
        prepend_view _ _ _ good accepted.1 accepted.2]
    · rfl
  · intro d u r found stored
    split at stored
    · cases stored
      exact prepend_framed _ _ _ (selectedGood _ valid found).1
    · cases stored

theorem table_pushFront_valid (t : Table) (id : Nat) (v : Bytes)
    (valid : t.valid) {u : Unit} {next : Table} (ok : t.pushFront id v = some (u,next)) :
    next.valid := by
  apply update_valid t id valid _ _ ok
  intro d u r found stored
  obtain ⟨bounds,sane⟩ := selectedGood _ valid found
  split at stored
  · rename_i accepted
    cases stored
    refine ⟨prepend_framed _ _ _ bounds,?_⟩
    rw [prepend_ring _ _ _ accepted.2]
    refine ⟨⟨previous_lt bounds.1,accepted.1,bounds.2.2⟩,?_⟩
    unfold Descriptor.ring at bounds
    unfold Ring.sane
    rw [prepend_view _ _ _ bounds accepted.1 accepted.2]
    exact List.forall_mem_cons.mpr ⟨accepted.2,sane⟩
  · cases stored

end RegScript.CSource.DeclaredBanks
