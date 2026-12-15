import RegScript.BankMoves
import RegScript.ReleaseMachine

namespace RegScript.CSource.DeclaredBanks
open BankStorage

/-- A bank's metadata lives outside the single variable-sized arena. -/
structure Descriptor where
  offset : Nat
  shape : Shape
  first : Nat
  count : Nat

def Descriptor.endPos (d : Descriptor) := d.offset + d.shape.capacity*d.shape.stride

def Descriptor.resident (d : Descriptor) (m : Arena) : Resident := ⟨m,d.first,d.count⟩
def Descriptor.ring (d : Descriptor) (m : Arena) := (d.resident m).view d.offset d.shape

def Descriptor.view (d : Descriptor) (m : Arena) : ReleaseMachine.Bank :=
  ⟨d.shape, (d.ring m).view d.shape⟩

def Separate (d other : Descriptor) := d.endPos ≤ other.offset ∨ other.endPos ≤ d.offset

def Framed (d : Descriptor) (m m' : Arena) := ∀ addr,
  addr < d.offset ∨ d.endPos ≤ addr → m' addr = m addr

private theorem slotEnd (d : Descriptor) {i : Nat} (within : i < d.shape.capacity) :
    slotBase d.offset d.shape.stride i + d.shape.stride ≤ d.endPos :=
  slots_disjoint within

theorem replace_framed (d : Descriptor) (m : Arena) (i : Nat) (v : Slot)
    (within : i < d.shape.capacity) :
    Framed d m (replaceSlot m d.offset d.shape.stride i v) := by
  intro a outside
  apply replace_outside
  have upper := slotEnd d within
  have lower : d.offset ≤ slotBase d.offset d.shape.stride i := by simp [slotBase]
  omega

theorem move_framed (d : Descriptor) (m : Arena) (pos n : Nat)
    (first : d.first < d.shape.capacity) (live : pos+n < d.shape.capacity) :
    Framed d m (moveSuffix m d.offset d.shape.stride d.first d.shape.capacity pos n) := by
  induction n generalizing pos m with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a outside
    rw [moveSuffix, ih _ _ (by omega) a outside]
    exact replace_framed _ _ _ _ (Deque.index_lt first (by omega)) _ outside

private theorem other_view (m m' : Arena) (d other : Descriptor)
    (disjoint : Separate d other) (framed : Framed d m m') (valid : (other.ring m).valid other.shape) :
    other.view m' = other.view m := by
  have first := valid.1
  have count := valid.2.1
  change other.first < other.shape.capacity at first
  change other.count ≤ other.shape.capacity at count
  apply congrArg (ReleaseMachine.Bank.mk other.shape)
  apply List.ext_getElem
  · simp [Descriptor.ring, Descriptor.resident, Resident.view]
  · intro i hi _
    have logical : i < other.count := by simpa [Descriptor.ring, Descriptor.resident, Resident.view] using hi
    simp only [get_view, Ring.atForward, Descriptor.ring, Descriptor.resident, Resident.view]
    congr 1
    funext k
    simp only [project]
    split
    · rename_i inside
      apply framed
      have idx := Deque.index_lt first (show i ≤ other.shape.capacity by omega)
      have upper := slotEnd other idx
      have lo : other.offset ≤ slotBase other.offset other.shape.stride
          (Deque.index other.first i other.shape.capacity) := by simp [slotBase]
      unfold Separate at disjoint
      omega
    · rfl

structure Table where
  arena : Arena
  banks : List Descriptor

def Table.view (t : Table) : List ReleaseMachine.Bank := t.banks.map (·.view t.arena)

def Table.valid (t : Table) : Prop :=
  (∀ b ∈ t.banks, (b.ring t.arena).valid b.shape ∧ (b.ring t.arena).sane b.shape) ∧
  (∀ i j (hi : i < t.banks.length) (hj : j < t.banks.length), i ≠ j →
    Separate t.banks[i] t.banks[j]) ∧
  ∀ b ∈ t.banks, b.shape.capacity ≤ 520000

def Table.publish (t : Table) (id : Nat) (resident : Resident) (d : Descriptor) : Table :=
  ⟨resident.arena,t.banks.set id {d with first := resident.first, count := resident.count}⟩

/-- Any bank primitive with a write confined to the selected allocation
publishes exactly one logical replacement, even if its slots wrapped. -/
theorem publish_eq (t : Table) (id : Nat) (resident : Resident) (d : Descriptor)
    (selected : t.banks[id]? = some d) (valid : t.valid) (framed : Framed d t.arena resident.arena) :
    (t.publish id resident d).view = t.view.set id
      ⟨d.shape,(resident.view d.offset d.shape).view d.shape⟩ := by
  obtain ⟨hid,hd⟩ := List.getElem_of_getElem? selected
  apply List.ext_getElem
  · simp [Table.view, Table.publish]
  · intro j hj _
    have hj' : j < t.banks.length := by simpa [Table.view, Table.publish] using hj
    by_cases same : id = j
    · subst j
      simp [Table.view, Table.publish, Descriptor.view, Descriptor.ring, Descriptor.resident]
    · simp only [Table.view, Table.publish, List.getElem_map, List.getElem_set, same]
      apply other_view t.arena resident.arena d t.banks[j]
      · rw [←hd]; exact valid.2.1 id j hid hj' same
      · exact framed
      · exact (valid.1 _ (List.getElem_mem hj')).1

/-- Updating the cursor and live count preserves the allocation boundaries
used by every later instruction. -/
theorem publish_valid (t : Table) (id : Nat) (r : Resident) (d : Descriptor)
    (selected : t.banks[id]? = some d) (valid : t.valid) (framed : Framed d t.arena r.arena)
    (bounds : (r.view d.offset d.shape).valid d.shape)
    (sane : (r.view d.offset d.shape).sane d.shape) : (t.publish id r d).valid := by
  obtain ⟨hid,hd⟩ := List.getElem_of_getElem? selected
  constructor
  · intro b member
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
    have jbound : j < t.banks.length := by simpa [Table.publish] using hj
    simp only [Table.publish, List.getElem_set]
    split
    · exact ⟨bounds,sane⟩
    · rename_i distinct
      have old := valid.1 _ (List.getElem_mem jbound)
      have sep := valid.2.1 id j hid jbound distinct
      rw [hd] at sep
      have eq := congrArg ReleaseMachine.Bank.values (other_view _ _ _ _ sep framed old.1)
      refine ⟨old.1,fun v hv => old.2 v ?_⟩
      change v ∈ (t.banks[j].view r.arena).values at hv
      rwa [eq] at hv
  · constructor
    · intro i j hi hj neq
      have hi' : i < t.banks.length := by simpa [Table.publish] using hi
      have hj' : j < t.banks.length := by simpa [Table.publish] using hj
      have sep := valid.2.1 i j hi' hj' neq
      simp only [Table.publish,List.getElem_set]
      by_cases ei : id = i
      · subst i
        rw [hd] at sep
        simpa [neq, Separate, Descriptor.endPos] using sep
      · by_cases ej : id = j
        · subst j
          rw [hd] at sep
          simpa [ei, Separate, Descriptor.endPos] using sep
        · simpa [ei,ej] using sep
    · intro b member
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
      have jbound : j < t.banks.length := by simpa [Table.publish] using hj
      simp only [Table.publish,List.getElem_set]
      split
      · change d.shape.capacity ≤ 520000
        rw [←hd]
        exact valid.2.2 _ (List.getElem_mem hid)
      · exact valid.2.2 _ (List.getElem_mem jbound)


end RegScript.CSource.DeclaredBanks
