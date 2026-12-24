import RegScript.CSourceReleaseSegments
import RegScript.CSource.Bank.Span

namespace RegScript.CSource.MemoryServices
open VM ReleaseMachine

private theorem bind_run (a : Op α) (k : α → Op β) (s : State) :
    (a >>= k) s = (a s).bind (fun p => k p.1 p.2) := rfl

private theorem guard_run {p : Prop} [Decidable p] {k : Unit → Op α} {s t : State} {a : α}
    (ok : (guard p >>= k) s = some (a,t)) : p ∧ k () s = some (a,t) := by
  unfold guard at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · cases ok

/-- Every successful selector adds at least one span. The C counter
cannot skip past the end by appending a plural selector. -/
theorem append_bound {ord : Option Nat} {parts out : List Bytes} {sel : UInt8} {s t : State}
    (ok : append ord parts sel s = some (out,t)) :
    parts.length < out.length ∧ out.length ≤ 64 := by
  rw [append_eq] at ok
  unfold appendSegment at ok
  dsimp only at ok
  split at ok
  · rw [bind_run] at ok
    obtain ⟨⟨b,u⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fits,last⟩ := guard_run rest
    rw [bind_run] at last
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    simp only [List.length_append,List.length_drop]
    rw [Nat.sub_sub_self fits.1]
    omega
  · obtain ⟨fits,last⟩ := guard_run ok
    rw [bind_run] at last
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

def collect (ord : Option Nat) (iterations : List Nat) (parts : List Bytes) : Op (List Bytes) :=
  iterations.foldlM (init := parts) fun acc _ => do
    append ord acc (← ReleaseReaders.codeByte)

theorem segmentList_loop (ord : Option Nat) (n : Nat) : segmentList ord n = (do
    guard (n ≤ segmentCode.limit)
    debit (RestrictedC.unitsProgram.eval n segmentCode.unit)
    let parts ← collect ord (List.range n) []
    debit (RestrictedC.unitsProgram.eval parts.length segmentCode.unit)
    return parts) := rfl

theorem segments_loop (ord : Option Nat) : segments ord = (do
    segmentList ord (← ReleaseReaders.codeByte).toNat) := rfl

private theorem collect_bound {ord : Option Nat} {iterations : List Nat}
    {parts out : List Bytes} {s t : State} (room : parts.length ≤ 64)
    (ok : collect ord iterations parts s = some (out,t)) :
    parts.length + iterations.length ≤ out.length ∧ out.length ≤ 64 := by
  induction iterations generalizing parts s with
  | nil =>
    cases ok
    exact ⟨Nat.le_refl _,room⟩
  | cons i is ih =>
    rw [collect,List.foldlM_cons,bind_run] at ok
    obtain ⟨⟨mid,u⟩,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [bind_run] at step
    obtain ⟨⟨_,_⟩,_,add⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨grows,bound⟩ := append_bound add
    obtain ⟨more,last⟩ := ih bound rest
    simp only [List.length_cons]
    exact ⟨by omega,last⟩

/-- This holds at every loop head, even when the next selector, read
or debit will fail. Thus *used != 64 suffices to address parts[*used]. -/
theorem prefix_safe {ord : Option Nat} {i : Nat} {parts : List Bytes} {s t : State}
    (ok : collect ord (List.range i) [] s = some (parts,t)) :
    i ≤ parts.length ∧ parts.length ≤ 64 ∧
      (parts.length ≠ 64 ↔ parts.length < 64) := by
  have h := collect_bound (by decide) ok
  simp only [List.length_nil,List.length_range] at h
  omega

/-- Both debits and all selector reads must succeed before the caller
uses this count as a pricing input. -/
theorem segmentList_bound {ord : Option Nat} {n : Nat} {parts : List Bytes} {s t : State}
    (ok : segmentList ord n s = some (parts,t)) : parts.length ≤ 64 := by
  rw [segmentList_loop] at ok
  obtain ⟨_,paid⟩ := guard_run ok
  rw [bind_run] at paid
  obtain ⟨⟨_,_⟩,_,read⟩ := Option.bind_eq_some_iff.mp paid
  rw [bind_run] at read
  obtain ⟨⟨_,_⟩,loop,tail⟩ := Option.bind_eq_some_iff.mp read
  rw [bind_run] at tail
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp tail
  cases done
  exact (prefix_safe loop).2.1

theorem segments_bound {ord : Option Nat} {parts : List Bytes} {s t : State}
    (ok : segments ord s = some (parts,t)) : parts.length ≤ 64 := by
  rw [segments_loop,bind_run] at ok
  obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  exact segmentList_bound next

/-- The plural guard evaluates the sum before comparing it to 64.
Even a group that fails this guard cannot wrap the narrower size_t. -/
theorem group_total {ord : Option Nat} {i : Nat} {parts : List Bytes} {s t : State}
    (ok : collect ord (List.range i) [] s = some (parts,t))
    {sel : UInt8} (group : segmentCode.groupLo ≤ sel.toNat ∧ sel.toNat ≤ segmentCode.groupHi) :
    let k := sel.toNat - segmentCode.groupLo + 1
    1 ≤ k ∧ k ≤ 64 ∧ parts.length + k ≤ 128 ∧
      (parts.length.toUInt32 + k.toUInt32).toNat = parts.length + k := by
  have bound := (prefix_safe ok).2.1
  rw [segment_code] at group ⊢
  change 128 ≤ sel.toNat ∧ sel.toNat ≤ 191 at group
  simp only [RestrictedC.segmentProgram,UInt32.toNat_add,UInt32.toNat_ofNat']
  omega

/-- In the plural copy loop the bank count has already been reduced.
The source index still names an old live slot, and the destination
postincrement writes within the span array. -/
theorem group_span (base first count capacity stride k j : UInt32) (used : Nat)
    (positive : 0 < stride.toNat) (valid : first < capacity) (live : count ≤ capacity)
    (enough : k ≤ count) (room : used + k.toNat ≤ 64) (iter : j < k)
    (layout : base.toNat + capacity.toNat * stride.toNat ≤ 520000) :
    let pos := count - k + j
    let slot := Deque.indexCode.eval first pos capacity
    let start := DeclaredBanks.slotCode.eval base.toNat stride.toNat slot.toNat
    used + j.toNat < 64 ∧ pos < count ∧
      start = base.toNat + Deque.index first.toNat (count.toNat - k.toNat + j.toNat)
        capacity.toNat * stride.toNat ∧
      base.toNat ≤ start ∧ start + stride.toNat ≤ base.toNat + capacity.toNat * stride.toNat := by
  have lt := UInt32.lt_iff_toNat_lt.mp iter
  have fits := UInt32.le_iff_toNat_le.mp enough
  have below : count.toNat - k.toNat + j.toNat < count.toNat := by omega
  have index : (count - k + j).toNat = count.toNat - k.toNat + j.toNat := by
    rw [UInt32.toNat_add,UInt32.toNat_sub_of_le _ _ enough,
      Nat.mod_eq_of_lt (Nat.lt_trans below count.toNat_lt)]
  have old : count - k + j < count := UInt32.lt_iff_toNat_lt.mpr (by rw [index]; exact below)
  have pos : count - k + j ≤ capacity := by
    rw [UInt32.le_iff_toNat_le,index]
    exact Nat.le_trans (Nat.le_of_lt below) (UInt32.le_iff_toNat_le.mp live)
  obtain ⟨_,offset,bounds⟩ := BankAddress.slot_span base first (count - k + j) capacity stride
    positive valid pos (by omega)
  rw [index] at offset
  exact ⟨by omega,old,offset,bounds⟩

end RegScript.CSource.MemoryServices
