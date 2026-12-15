import RegScript.BankMemmove
import RegScript.CSourceReleaseSegments

namespace RegScript.CSource.DeclaredBanks
open BankStorage

/-- The parts array stores an address and length. Its length is captured
even for variable slots and never reread from their subsequently stale
headers. -/
structure Borrow where
  address : Nat
  len : Nat

def Borrow.bytes (b : Borrow) (m : Arena) : Bytes :=
  List.ofFn fun i : Fin b.len => m (b.address+i.val)

def borrowAt (m : Arena) (d : Descriptor) (forward : Nat) : Borrow :=
  let base := slotBase d.offset d.shape.stride (Deque.index d.first forward d.shape.capacity)
  if d.shape.stride = d.shape.width then ⟨base,d.shape.width⟩
  else ⟨base+2,(m base).toNat ||| ((m (base+1)).toNat <<< 8)⟩

theorem borrowAt_bytes (m : Arena) (d : Descriptor) (i : Nat) :
    (borrowAt m d i).bytes m = (d.resident m).at d.offset d.shape i := by
  unfold borrowAt
  by_cases fixed : d.shape.stride = d.shape.width
  · rw [if_pos fixed]
    simp [Borrow.bytes, Descriptor.resident, Resident.at, payload, fixed]
  · rw [if_neg fixed]
    simp [Borrow.bytes, Descriptor.resident, Resident.at, payload, fixed]

def cut (t : Table) (d : Descriptor) (n : Nat) : Resident := ⟨t.arena,d.first,d.count-n⟩

private theorem cut_values (t : Table) (d : Descriptor) (n : Nat) :
    ((cut t d n).view d.offset d.shape).view d.shape = (d.view t.arena).values.take (d.count-n) := by
  apply List.ext_getElem
  · simp [cut, Resident.view, Descriptor.view, Descriptor.ring, Descriptor.resident]
  · intro i _ _
    simp [cut, Resident.view, Descriptor.view, Descriptor.ring, Descriptor.resident, Ring.atForward]

def captureGroup (t : Table) (d : Descriptor) (n : Nat) : List Borrow :=
  List.ofFn fun i : Fin n => borrowAt t.arena d (d.count-n+i.val)

/-- The translated C loop first subtracts the count, then visits the
old suffix in forward order. Its returned pointers refer to the original
contents even when the physical slots wrap at capacity. -/
theorem capture_group_eq (t : Table) (d : Descriptor) (n : Nat) (enough : n ≤ d.count)
    (sane : (d.ring t.arena).sane d.shape) :
    (captureGroup t d n).map (·.bytes t.arena) = (d.view t.arena).values.drop (d.count-n) := by
  apply List.ext_getElem
  · simp [captureGroup, Descriptor.view, Descriptor.ring, Descriptor.resident, Resident.view]; omega
  · intro i hi _
    have less : i < n := by simpa [captureGroup] using hi
    have live : d.count-n+i < (d.resident t.arena).count := by change _ < d.count; omega
    simp [captureGroup, borrowAt_bytes, at_eq sane live, Descriptor.view, Descriptor.ring]

/-- Only bank metadata is written between the first borrowed part and the
last. A later result write may reuse any popped slot. -/
def Table.capture (t : Table) (id n : Nat) : Option (List Borrow × Table) := do
  let d ← t.banks[id]?
  guard (n ≤ d.count)
  return (captureGroup t d n, t.publish id (cut t d n) d)

theorem capture_arena {t next : Table} {id n : Nat} {parts : List Borrow}
    (ok : t.capture id n = some (parts,next)) : next.arena = t.arena := by
  unfold Table.capture at ok
  cases h : t.banks[id]? with
  | none => simp [h] at ok
  | some d =>
    by_cases enough : n ≤ d.count <;> simp [h,guard,enough,failure] at ok
    rw [←ok.2]; rfl

theorem capture_table (t : Table) (id n : Nat) (d : Descriptor)
    (valid : t.valid) (selected : t.banks[id]? = some d) (enough : n ≤ d.count) :
    ∃ parts next, t.capture id n = some (parts,next) ∧ next.arena = t.arena ∧ next.valid ∧
      parts.map (·.bytes next.arena) = (d.view t.arena).values.drop (d.count-n) ∧
      next.view = t.view.set id ⟨d.shape,(d.view t.arena).values.take (d.count-n)⟩ := by
  obtain ⟨hi,hd⟩ := List.getElem_of_getElem? selected
  have member : d ∈ t.banks := hd ▸ List.getElem_mem hi
  obtain ⟨bounds,sane⟩ := valid.1 d member
  have frame : Framed d t.arena (cut t d n).arena := fun _ _ => rfl
  have bounds' : ((cut t d n).view d.offset d.shape).valid d.shape := by
    obtain ⟨hf,hc,hw⟩ := bounds
    exact ⟨hf,Nat.le_trans (Nat.sub_le ..) hc,hw⟩
  have sane' : ((cut t d n).view d.offset d.shape).sane d.shape := by
    intro v hv
    rw [cut_values] at hv
    exact sane v (List.mem_of_mem_take hv)
  refine ⟨captureGroup t d n,t.publish id (cut t d n) d,?_,rfl,publish_valid t id _ d selected valid frame bounds' sane',capture_group_eq t d n enough sane,?_⟩
  · simp [Table.capture, selected, guard, enough]
  · rw [publish_eq _ _ _ _ selected valid frame, cut_values]

/-- Any sequence of plural selectors preserves every previously borrowed
pointer. Register, constant and single bank selectors do not touch the
arena either. -/
theorem captures_preserve (schedule : List (Nat × Nat)) (t next : Table) (parts : List Borrow)
    (ok : schedule.foldlM (fun cur q => (cur.capture q.1 q.2).map Prod.snd) t = some next) :
    parts.map (·.bytes next.arena) = parts.map (·.bytes t.arena) := by
  induction schedule generalizing t with
  | nil =>
    simp at ok; subst next; rfl
  | cons step tail ih =>
    cases cap : t.capture step.1 step.2 with
    | none => simp [List.foldlM_cons, cap] at ok
    | some pair =>
      obtain ⟨_,t'⟩ := pair
      simp only [List.foldlM_cons,cap,Option.map_some] at ok
      rw [ih t' ok, capture_arena cap]

/-- The physically captured group implements one plural source selector
in the ordinary evaluator. Each returned pointer survives to the point
at which the parts are consumed. -/
theorem append_capture (t : Table) (s : ReleaseMachine.State) (d : Descriptor)
    (ord : Option Nat) (parts : List Bytes) (sel : UInt8)
    (valid : t.valid) (view : s.banks = t.view) (selected : t.banks[0]? = some d)
    (group : 128 ≤ sel.toNat ∧ sel.toNat < 192) (enough : sel.toNat-127 ≤ d.count)
    (room : parts.length + (sel.toNat-127) ≤ 64) :
    ∃ spans next, t.capture 0 (sel.toNat-127) = some (spans,next) ∧ next.valid ∧
      MemoryServices.append ord parts sel s =
        some (parts ++ spans.map (·.bytes next.arena), {s with banks := next.view}) := by
  obtain ⟨spans,next,cap,_,ok,bytes,banks⟩ :=
    capture_table t 0 (sel.toNat-127) d valid selected enough
  refine ⟨spans,next,cap,ok,?_⟩
  have found : t.view[0]? = some (d.view t.arena) := by simp [Table.view,selected]
  have count : (d.view t.arena).values.length = d.count := by
    simp [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view]
  have size : sel.toNat ≤ d.count+127 := by omega
  rw [MemoryServices.append_eq,bytes,banks]
  simp [ReleaseMachine.appendSegment, group, ReleaseMachine.bank, ReleaseMachine.setBank,
    StateT.bind, bind, guard, found, room, count, size, view]
  change _ = some (_, {s with banks := t.view.set 0 _})
  rw [←view]
  rfl

end RegScript.CSource.DeclaredBanks
