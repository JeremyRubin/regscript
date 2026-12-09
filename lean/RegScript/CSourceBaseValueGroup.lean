import RegScript.CSourceBaseValueRelease
import RegScript.CSourceExecState

namespace RegScript.CSource.Segments
open VM CellWrite MixedExec Native

private def releaseAll (q : Dest.State σ) (ids : List Nat) :=
  ids.foldl (fun s i => CellRelease.call s i.toUInt16) q

private theorem release_bytes (q : Dest.State σ) (ids : List Nat) (span : Operand.Borrow) :
    span.bytes (releaseAll q ids).memory = span.bytes q.memory := by
  induction ids generalizing q with
  | nil => rfl
  | cons i ids ih =>
    exact (ih (CellRelease.call q i.toUInt16)).trans (CellRelease.bytes_eq ..)

private theorem release_pool (e : Env σ) (q : Dest.State σ) (ids : List Nat)
    (small : ∀ i ∈ ids, i < 1000) :
    (Dest.observe e.d e.layout (releaseAll q ids)).cells =
      (Dest.observe e.d e.layout q).cells.releaseGroup ids := by
  induction ids generalizing q with
  | nil => rfl
  | cons i ids ih =>
    have exactId : i.toUInt16.toNat = i := Nat.mod_eq_of_lt (by have := small i (by simp); omega)
    rw [show releaseAll q (i :: ids) = releaseAll (CellRelease.call q i.toUInt16) ids from rfl,
      ih _ (fun j h => small j (.tail _ h)), CellRelease.pool_eq, exactId]; rfl

private theorem release_away (e : Env σ) (q : Dest.State σ) (ids : List Nat)
    (small : ∀ i ∈ ids, i < 1000) (j : Nat) (away : j ∉ ids) :
    (Dest.observe e.d e.layout (releaseAll q ids)).value j = (Dest.observe e.d e.layout q).value j := by
  induction ids generalizing q with
  | nil => rfl
  | cons i ids ih =>
    have exactId : i.toUInt16.toNat = i := Nat.mod_eq_of_lt (by have := small i (by simp); omega)
    simp only [List.mem_cons, not_or] at away
    rw [show releaseAll q (i :: ids) = releaseAll (CellRelease.call q i.toUInt16) ids from rfl,
      ih _ (fun k h => small k (.tail _ h)) away.2,
      CellRelease.value_away _ _ _ _ _ (by simpa only [exactId] using away.1)]

private theorem release_shape (e : Env σ) (q : Dest.State σ) (ids : List Nat) :
    let done := releaseAll q ids
    done.order = q.order ∧ done.mainCount = q.mainCount ∧ done.altCount = q.altCount ∧
    (Dest.observe e.d e.layout done).registers = (Dest.observe e.d e.layout q).registers ∧
    (Dest.Resident e.layout q.memory → Dest.Resident e.layout done.memory) := by
  induction ids generalizing q with
  | nil => exact ⟨rfl,rfl,rfl,rfl,id⟩
  | cons i ids ih =>
    have h := ih (CellRelease.call q i.toUInt16)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans (CellRelease.regs_eq ..),
      fun res => h.2.2.2.2 (CellRelease.resident res _)⟩

private def groupLoop (e : Env σ) (q : Dest.State σ) : List Nat → Option (List Bytes × Dest.State σ)
  | [] => some ([],q)
  | id :: ids => do
    let span ← Operand.readCell e.fetch e.layout q.memory (15+id)
    let (vs, done) ← groupLoop e (CellRelease.call q id.toUInt16) ids
    return (span.bytes done.memory :: vs, done)

private theorem groupLoop_eq (e : Env σ) (q : Dest.State σ) (ids : List Nat) (unique : ids.Nodup)
    (small : ∀ i ∈ ids, i < 1000 ∧ (q.memory.length (15+i)).toNat ≤ 520)
    (res : Dest.Resident e.layout q.memory) :
    groupLoop e q ids = some (ids.map (Dest.observe e.d e.layout q).value, releaseAll q ids) := by
  induction ids generalizing q with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨away, distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨bound, len⟩ := small i (.head _)
    have exactId : i.toUInt16.toNat = i := Nat.mod_eq_of_lt (by omega)
    obtain ⟨span, read, _, contents⟩ := Operand.readCell_eq e.fetch e.d e.layout q.memory (15+i) res
      (by change 15+i < 1015; omega) (res.width ▸ len)
    have same (j : Nat) (mem : j ∈ ids) : j ≠ i := fun eq => away (eq ▸ mem)
    have tail := ih (CellRelease.call q i.toUInt16) distinct (fun j h =>
      ⟨(small j (.tail _ h)).1, by
        change (if 15 + j = 15 + i.toUInt16.toNat then q.freeHead.toNat.toUInt16 else q.memory.length (15+j)).toNat ≤ 520
        simp [exactId, same j h, (small j (.tail _ h)).2]⟩) (CellRelease.resident res _)
    have peers := List.map_congr_left (l := ids) (fun j h =>
      CellRelease.value_away e.d e.layout q i.toUInt16 j (by simpa only [exactId] using same j h))
    simp only [groupLoop, read, bind, Option.bind_some, tail, pure, release_bytes, CellRelease.bytes_eq, contents, peers, List.map_cons]
    change some (_ :: _, _) = some ((if i < 1000 then _ else _) :: _, _)
    rw [if_pos bound]; rfl

private def indices (q : Dest.State σ) (k : Nat) : List Nat :=
  (List.range' (q.mainCount.toNat - k) k).map fun j => (q.order j).toNat

private theorem indices_eq (e : Env σ) (q : Dest.State σ) (k : Nat) (depth : k ≤ q.mainCount.toNat) :
    indices q k = (Dest.observe e.d e.layout q).groupIds k := by
  unfold indices Store.groupIds Store.mainIds
  simp only [← List.map_take, List.take_reverse, ← List.map_reverse, List.reverse_reverse,
    List.length_range', List.range_eq_range', List.drop_range', Nat.mul_one, Nat.zero_add]
  change _ = (List.range' (q.mainCount.toNat-k) (q.mainCount.toNat-(q.mainCount.toNat-k))).map _
  rw [Nat.sub_sub_self depth]; rfl

def group (e : Env σ) (q : Dest.State σ) (k : Nat) : Option (List Bytes × Dest.State σ) :=
  groupLoop e {q with mainCount := q.mainCount-k.toUInt16} (indices q k)

/-- The loop releases the selected suffix in bottom-to-top order. A stale
free-list length never contributes a value to the resulting machine. -/
theorem group_eq (e : Env σ) (q : Dest.State σ) (k : Nat) (vm : Machine) {free : List Nat}
    (owns : (Dest.observe e.d e.layout q).Valid free) (res : Dest.Resident e.layout q.memory)
    (depth : k ≤ q.mainCount.toNat) :
    ∃ parts next, group e q k = some (parts,next) ∧
      parts = (((Dest.observe e.d e.layout q).view vm).stack.take k).reverse ∧
      (∃ fresh, (Dest.observe e.d e.layout next).Valid fresh) ∧ Dest.Resident e.layout next.memory ∧
      (Dest.observe e.d e.layout next).view vm =
        { (Dest.observe e.d e.layout q).view vm with stack := ((Dest.observe e.d e.layout q).view vm).stack.drop k } := by
  let old := Dest.observe e.d e.layout q
  let ids := indices q k
  have idsEq : ids = old.groupIds k := indices_eq e q k depth
  have members (j : Nat) (h : j ∈ ids) : j ∈ old.mainIds := by
    rw [idsEq] at h
    exact List.mem_of_mem_take (List.mem_reverse.mp h)
  have unique := owns.owners.partition.symm.nodup List.nodup_range
  have liveUnique : old.mainIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp unique).1).1
  have distinct : ids.Nodup := by rw [idsEq]; exact (List.reverse_perm _).symm.nodup liveUnique.take
  have small (j : Nat) (h : j ∈ ids) : j < 1000 ∧ (q.memory.length (15+j)).toNat ≤ 520 := by
    have mem := List.mem_append_left old.altIds (members j h)
    have jlt := List.mem_range.mp (owns.owners.partition.subset (List.mem_append_left free mem))
    have bounds := owns.live j mem
    exact ⟨Nat.lt_of_lt_of_le jlt owns.owners.capacity, by change (Dest.observe e.d e.layout q).cells.lengthAt j ≤ 520; rw [← bounds.1]; exact bounds.2⟩
  let cut := {q with mainCount := q.mainCount-k.toUInt16}
  let done := releaseAll cut ids
  have run := groupLoop_eq e cut ids distinct small res
  have exactK : k.toUInt16.toNat = k := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt depth q.mainCount.toNat_lt)
  have sub : cut.mainCount.toNat = old.mainCount-k := by
    rw [show cut.mainCount = q.mainCount-k.toUInt16 from rfl, UInt16.toNat_sub_of_le _ _
      (by simpa only [UInt16.le_iff_toNat_le, exactK] using depth), exactK]; rfl
  let model := old.dropGroup k
  have valid := Store.dropGroup_valid owns k
  change model.Valid _ at valid
  have shape := release_shape e cut ids
  have pool : (Dest.observe e.d e.layout done).cells = model.cells := by
    rw [show done = releaseAll cut ids from rfl, release_pool e cut ids (fun j h => (small j h).1), idsEq]; rfl
  have main : (Dest.observe e.d e.layout done).mainIds = model.mainIds := by
    change (List.range done.mainCount.toNat).reverse.map (fun j => (done.order j).toNat) = _
    rw [shape.2.1, shape.1, sub]; rfl
  have alt : (Dest.observe e.d e.layout done).altIds = model.altIds := by
    change (List.range' (1000-done.altCount.toNat) done.altCount.toNat).map (fun j => (done.order j).toNat) = _
    rw [shape.2.2.1, shape.1]; rfl
  have regs : (Dest.observe e.d e.layout done).registers = model.registers := shape.2.2.2.1
  have separate := List.nodup_append.mp (valid.owners.partition.symm.nodup List.nodup_range)
  have same (j : Nat) (h : j ∈ model.mainIds ++ model.altIds) :
      (Dest.observe e.d e.layout done).value j = model.value j := by
    apply release_away e cut ids (fun i mem => (small i mem).1)
    intro mem
    have released : j ∈ (old.groupIds k).reverse ++ free :=
      List.mem_append_left _ (List.mem_reverse.mpr (idsEq ▸ mem))
    exact separate.2.2 _ h _ released rfl
  have valid' : (Dest.observe e.d e.layout done).Valid ((old.groupIds k).reverse ++ free) := by
    refine ⟨by simpa only [pool, main, alt] using valid.owners, ?_, ?_⟩
    · intro j mem
      rw [main, alt] at mem
      rw [same j mem, pool]; exact valid.live j mem
    · rw [regs]; exact valid.named
  have view' : (Dest.observe e.d e.layout done).view vm = model.view vm := by
    unfold Store.view
    rw [main, alt, regs, List.map_congr_left (fun j h => same j (List.mem_append_left _ h)),
      List.map_congr_left (fun j h => same j (List.mem_append_right _ h))]
  have native := Store.group_view old k vm
  refine ⟨_, done, run, ?_, ⟨_, valid'⟩, shape.2.2.2.2 res, view'.trans native.2⟩
  change ids.map old.value = _
  rw [idsEq]; exact native.1

end RegScript.CSource.Segments
