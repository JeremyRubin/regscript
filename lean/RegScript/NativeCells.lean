import RegScript.CWrite

namespace RegScript.Native

/-- The allocator fields of Machine and the stack portion of the workspace
length table. A free slot's length word contains the next free identifier. -/
structure Cells where
  used : Nat
  freeHead : Nat
  lengthAt : Nat → Nat

namespace Cells
private abbrev sentinel := 65535

def Linked (word : Nat → Nat) : Nat → List Nat → Prop
  | head, [] => head = sentinel
  | head, id :: ids => head = id ∧ Linked word (word id) ids

/-- The live IDs from both ends of order[] and the chain from free_head
partition exactly the IDs below used. Permutation permits either stack
order while retaining uniqueness, disjointness and cardinality. -/
structure Owns (p : Cells) (live free : List Nat) : Prop where
  capacity : p.used ≤ 1000
  partition : (live ++ free).Perm (List.range p.used)
  links : Linked p.lengthAt p.freeHead free

theorem empty_owns (oldLengths : Nat → Nat) : Owns ⟨0, sentinel, oldLengths⟩ [] [] :=
  ⟨Nat.zero_le _, .refl _, rfl⟩

private theorem Linked.update {word : Nat → Nat} {id len : Nat}
    {free : List Nat} {head : Nat} (old : Linked word head free) (outside : id ∉ free) :
    Linked (fun j => if j = id then len else word j) head free := by
  induction free generalizing head with
  | nil => exact old
  | cons first rest ih =>
    obtain ⟨same, next⟩ := old
    subst head
    have ne : first ≠ id := fun h => outside (by simp [h])
    exact ⟨rfl, by simpa [ne] using ih next (fun h => outside (List.mem_cons_of_mem _ h))⟩

/-- Updating a live cell's payload length leaves the entire free chain intact. -/
def setLength (p : Cells) (id len : Nat) : Cells :=
  {p with lengthAt := fun j => if j = id then len else p.lengthAt j}

theorem setLength_owns {p : Cells} {live free : List Nat} (h : p.Owns live free)
    {id : Nat} (active : id ∈ live) (len : Nat) : (p.setLength id len).Owns live free := by
  have unique := h.partition.symm.nodup List.nodup_range
  have outside : id ∉ free := fun member => (List.nodup_append.mp unique).2.2 _ active _ member rfl
  exact ⟨h.capacity, h.partition, h.links.update outside⟩

/-- alloc_cell followed by a successful write_cell. The fresh and reused
cases both install the new length only after reading the old link. -/
def acquire (p : Cells) (len : Nat) : Nat × Cells :=
  if p.freeHead = sentinel then (p.used, ({p with used := p.used + 1}.setLength p.used len))
  else (p.freeHead, ({p with freeHead := p.lengthAt p.freeHead}.setLength p.freeHead len))

theorem acquire_lengthAt (p : Cells) (len id : Nat) :
    (p.acquire len).2.lengthAt id = if id = (p.acquire len).1 then len else p.lengthAt id := by
  unfold acquire
  split <;> rfl

theorem acquire_owns {p : Cells} {live free : List Nat} (h : p.Owns live free)
    (space : live.length < 1000) (len : Nat) :
    let (id, next) := p.acquire len
    id < 1000 ∧ id ∉ live ∧ next.Owns (id :: live) free.tail := by
  cases free with
  | nil =>
    have head : p.freeHead = sentinel := h.links
    have old : live.Perm (List.range p.used) := by simpa using h.partition
    have count : live.length = p.used := by simpa using old.length_eq
    have fresh : p.used ∉ live := by simp [old.mem_iff]
    have bound := h.capacity
    rw [acquire, if_pos head]
    refine ⟨by omega, fresh, setLength_owns ?_ (List.mem_cons_self ..) len⟩
    refine ⟨by change p.used + 1 ≤ 1000; omega, ?_, head⟩
    simpa [List.range_succ] using (old.cons p.used).trans (List.perm_append_singleton _ _).symm
  | cons id ids =>
    obtain ⟨head, rest⟩ := h.links
    have order : (id :: (live ++ ids)).Perm (List.range p.used) := List.perm_middle.symm.trans h.partition
    have unique := List.nodup_cons.mp (order.symm.nodup List.nodup_range)
    have fresh : id ∉ live := fun mem => unique.1 (List.mem_append_left _ mem)
    have bounded : id < p.used := List.mem_range.mp (order.subset (by simp))
    have available : p.freeHead ≠ sentinel := by dsimp [sentinel]; have := h.capacity; omega
    rw [acquire, if_neg available, head]
    simp only [List.tail_cons]
    refine ⟨by have := h.capacity; omega, fresh, ?_⟩
    apply setLength_owns _ (List.mem_cons_self ..)
    exact ⟨h.capacity, order, by change Linked p.lengthAt (p.lengthAt id) ids; exact rest⟩

/-- The source writes the selected slot with memmove. Exclusivity ensures
the logical values of every other live slot survive that write. -/
theorem acquire_values {p : Cells} {live free : List Nat} (h : p.Owns live free)
    (space : live.length < 1000) (contents : Nat → Bytes) (bytes : Bytes) :
    let id := (p.acquire bytes.length).1
    (id :: live).map (fun j => if j = id then bytes else contents j) = bytes :: live.map contents := by
  dsimp only
  have fresh := (acquire_owns h space bytes.length).2.1
  simp only [List.map_cons, if_true, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j hj
  split
  · rename_i eq
    exact (fresh (eq ▸ hj)).elim
  · rfl

@[export regscript_allocated_id]
def allocatedId (used head : UInt16) := if head = 65535 then used else head

@[export regscript_head_after_acquire]
def headAfterAcquire (head link : UInt16) := if head = 65535 then head else link

theorem acquire_words (p : Cells) (len : Nat) (used head link : UInt16)
    (hu : used.toNat = p.used) (hh : head.toNat = p.freeHead)
    (hl : link.toNat = p.lengthAt p.freeHead) :
    (p.acquire len).1 = (allocatedId used head).toNat ∧
    (p.acquire len).2.freeHead = (headAfterAcquire head link).toNat := by
  have test : p.freeHead = sentinel ↔ head = 65535 := by rw [← hh]; exact UInt16.toNat_inj (a := head) (b := 65535)
  by_cases empty : head = 65535 <;>
    simp [acquire, allocatedId, headAfterAcquire, setLength, test, empty, hu, hh, hl]

/-- release_cell stores the old head in the discarded cell's length word. -/
def release (p : Cells) (id : Nat) : Cells :=
  {p.setLength id p.freeHead with freeHead := id}

theorem release_owns {p : Cells} {id : Nat} {live free : List Nat}
    (h : p.Owns (id :: live) free) : (p.release id).Owns live (id :: free) := by
  have unique := List.nodup_cons.mp (h.partition.symm.nodup List.nodup_range)
  have outside : id ∉ free := fun mem => unique.1 (List.mem_append_right _ mem)
  refine ⟨h.capacity, List.perm_middle.trans h.partition, rfl, ?_⟩
  simpa [release, setLength] using (h.links.update (len := p.freeHead) outside)

theorem perm_live {p : Cells} {a b free : List Nat} (h : p.Owns a free) (order : b.Perm a) :
    p.Owns b free := ⟨h.capacity, (order.append_right free).trans h.partition, h.links⟩

end Cells
end RegScript.Native
