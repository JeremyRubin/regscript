import RegScript.CSource.Physical.Effects
import RegScript.Extensions.BankSource

namespace RegScript.CSource.Physical.ActiveBank
open VM DeclaredBanks BankStorage Extensions

variable {ctx : Invocation}

/-- A replacement changes one descriptor and may write only within its
allocation. Publication preserves the original arena bounds. -/
structure Replacement (d : Descriptor) (m : Arena) (values : List Bytes) where
  resident : Resident
  framed : Framed d m resident.arena
  bounds : (resident.view d.offset d.shape).valid d.shape
  sane : (resident.view d.offset d.shape).sane d.shape
  contents : (resident.view d.offset d.shape).view d.shape = values

def publish (s : Machine ctx) {id : Nat} {d : Descriptor} {values : List Bytes}
    (found : s.table.banks[id]? = some d) (r : Replacement d s.table.arena values) :
    Machine ctx :=
  {s with table := s.table.publish id r.resident d
          valid := publish_valid _ _ _ _ found s.valid r.framed r.bounds r.sane
          fits := publish_fits s.fits found _}

theorem publish_view (s : Machine ctx) {id : Nat} {d : Descriptor} {values : List Bytes}
    (found : s.table.banks[id]? = some d) (r : Replacement d s.table.arena values) :
    view (publish s found r) =
      {view s with banks := s.table.view.set id ⟨d.shape,values⟩} := by
  simp only [view,publish,publish_eq _ _ _ _ found s.valid r.framed,r.contents]

theorem bank_view (s : Machine ctx) (id : Nat) :
    (view s).banks[id]? = s.table.banks[id]?.map (·.view s.table.arena) := by
  simp [view,Table.view]

def keep (s : Machine ctx) {id : Nat} {d : Descriptor} (found : s.table.banks[id]? = some d)
    (front back : Nat) (fits : front ≤ d.count) :
    Replacement d s.table.arena
      (((d.view s.table.arena).values.drop front).take (d.count-front-back)) := by
  let count := d.count-front-back
  let r : Resident := ⟨s.table.arena,BankSource.keptStart d.first d.shape.capacity front count,count⟩
  have valid := s.valid.1 d (List.mem_iff_getElem?.mpr ⟨id,found⟩)
  have start : d.first < d.shape.capacity := valid.1.1
  have room : d.count ≤ d.shape.capacity := valid.1.2.1
  have contents : (r.view d.offset d.shape).view d.shape =
      ((d.view s.table.arena).values.drop front).take count := by
    apply List.ext_getElem
    · simp only [length_view,Descriptor.view,List.length_take,List.length_drop]
      change count = min count (d.count-front)
      exact (Nat.min_eq_left (Nat.sub_le _ _)).symm
    · intro i hi _
      have live : i < d.count-front-back := by rw [length_view] at hi; exact hi
      simp only [List.getElem_take,List.getElem_drop,Descriptor.view,get_view,
        Ring.atForward,Descriptor.ring,Descriptor.resident,Resident.view,r]
      rw [BankSource.retained_slot start room live]
  refine ⟨r,fun _ _ => rfl,⟨?_,?_,valid.1.2.2⟩,?_,contents⟩
  · change BankSource.keptStart d.first d.shape.capacity front count < d.shape.capacity
    unfold BankSource.keptStart
    split
    · omega
    · exact Deque.index_lt start (by omega)
  · change d.count-front-back ≤ d.shape.capacity
    omega
  · intro v member
    rw [contents] at member
    exact valid.2 v (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem packed_get (xs : List Bytes) (ok : ∀ v ∈ xs, v.length = 32)
    (i j : Nat) (hi : i < xs.length) (hj : j < 32) :
    xs.flatten[i * 32 + j]? = xs[i][j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    simp only [List.forall_mem_cons] at ok
    cases i with
    | zero =>
      simp only [List.flatten_cons,List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add]
      exact List.getElem?_append_left (by omega)
    | succ i =>
      simp only [List.flatten_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by omega)]
      rw [show i * 32 + 32 + j - v.length = i * 32 + j by omega]
      exact ih ok.2 i (by simpa using hi)

/-- LOADPATH copies the contiguous wire bytes starting at slot zero.
Slots above the new count and all other banks retain their old bytes. -/
private def copy (m : Arena) (offset : Nat) (path : Bytes) : Arena := fun addr =>
  if offset ≤ addr then path[addr-offset]?.getD (m addr) else m addr

def load (s : Machine ctx) (d : Descriptor) (p : TxGet.AuthenticatedPath)
    (fixed : d.shape.isVariable = false) (width : d.shape.width = 32)
    (room : 128 ≤ d.shape.capacity) :
    Replacement d s.table.arena p.siblings := by
  let r : Resident := ⟨copy s.table.arena d.offset p.siblings.flatten,0,p.siblings.flatten.length/32⟩
  have stride : d.shape.stride = 32 := by simp [Shape.stride,fixed,width]
  have size := (TapPath.copy_bound p).1
  have depth := p.depth
  have count : r.count = p.siblings.length := by
    change p.siblings.flatten.length / 32 = _
    omega
  have contents : (r.view d.offset d.shape).view d.shape = p.siblings := by
    apply List.ext_getElem
    · rw [length_view]; exact count
    · intro i _ hi
      rw [get_view]
      have ix : Deque.index 0 i d.shape.capacity = i := by
        unfold Deque.index
        split <;> omega
      have len := p.width _ (List.getElem_mem hi)
      simp only [Ring.atForward,Resident.view,r,ix,readValue,fixed,Bool.false_eq_true,↓reduceIte,stride]
      apply List.ext_getElem
      · simp [len,fixed,width]
      · intro j hj hv
        have small : j < 32 := by omega
        simp only [List.getElem_ofFn,project,Nat.zero_add,small,↓reduceIte,slotBase,copy]
        rw [if_pos (by omega),show d.offset + i * 32 + j - d.offset = i * 32 + j by omega,
          packed_get p.siblings p.width _ _ hi small, List.getElem?_eq_getElem hv]
        rfl
  refine ⟨r,?_,⟨?_,?_,by omega⟩,?_,contents⟩
  · intro addr outside
    change copy _ _ _ _ = _
    unfold Descriptor.endPos at outside
    rw [stride] at outside
    unfold copy
    split
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · rfl
  · change 0 < d.shape.capacity
    omega
  · change r.count ≤ d.shape.capacity
    omega
  · intro v member
    rw [contents] at member
    simp [Shape.accepts,p.width v member,width]

end RegScript.CSource.Physical.ActiveBank
