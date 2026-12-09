import RegScript.NativeMachine
import RegScript.CPolicyStack
import RegScript.CPolicyWord

namespace RegScript.Native
open VM

namespace Store

private theorem depth_bound {s : Store} {free : List Nat} (h : s.Valid free) :
    s.mainCount + s.altCount ≤ 1000 := by
  have count := h.owners.partition.length_eq
  simp [mainIds, altIds] at count
  have := h.owners.capacity
  omega

private theorem valid_released {s t : Store} {free : List Nat} {id : Nat} (h : s.Valid free)
    (permuted : (id :: (t.mainIds ++ t.altIds)).Perm (s.mainIds ++ s.altIds))
    (pool : t.cells = s.cells.release id) (values : t.value = s.value)
    (regs : t.registers = s.registers) : t.Valid (id :: free) := by
  have front := Cells.perm_live h.owners permuted
  have unique := List.nodup_cons.mp (front.partition.symm.nodup List.nodup_range)
  refine ⟨pool ▸ Cells.release_owns front, ?_, regs ▸ h.named⟩
  intro i hi
  have ne : i ≠ id := fun eq => unique.1 (List.mem_append_left free (eq ▸ hi))
  have old := h.live i (permuted.subset (List.mem_cons_of_mem _ hi))
  simpa [pool, values, Cells.release, Cells.setLength, ne] using old

def altId (s : Store) := s.order (1000 - s.altCount)

def popAlt (s : Store) : Store :=
  {s with cells := s.cells.release s.altId, altCount := s.altCount - 1}

private theorem alt_pop_ids {s : Store} {free : List Nat} (h : s.Valid free) (present : 0 < s.altCount) :
    s.altIds = s.altId :: s.popAlt.altIds := by
  have cap := depth_bound h
  cases hc : s.altCount with
  | zero => omega
  | succ n =>
    have next : 999 - n + 1 = 1000 - n := by omega
    simp [altIds, popAlt, altId, hc, List.range'_succ, next]

theorem popAlt_valid {s : Store} {free : List Nat} (h : s.Valid free) (present : 0 < s.altCount) :
    s.popAlt.Valid (s.altId :: free) := by
  apply valid_released (t := s.popAlt) (id := s.altId) h _ rfl rfl rfl
  rw [alt_pop_ids h present]
  exact List.perm_middle.symm

theorem popAlt_view {s : Store} {free : List Nat} (h : s.Valid free)
    (present : 0 < s.altCount) (m : Machine) :
    (s.view m).alt = s.value s.altId :: (s.popAlt.view m).alt ∧
    s.popAlt.view m = {s.view m with alt := (s.view m).alt.tail} := by
  simp only [view, alt_pop_ids h present, List.map_cons, List.tail_cons]
  exact ⟨rfl, rfl⟩

end Store

namespace Resident
private abbrev Agree (ctx : Context) (budget : UInt32) (n : Resident) (m : Machine) :=
  n.Valid ctx budget ∧ n.view = m

private theorem write_agree {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (dst : Nat) (v : Bytes) : Option.Rel (Agree ctx budget) (s.write dst v) (s.view.write dst v) := by
  rw [← write_view h]
  cases ok : s.write dst v with
  | none => exact .none
  | some t => exact .some ⟨write_valid h ok, rfl⟩

private theorem bounded_source {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (it : Option Nat) (sel : UInt8) {v : Bytes} (got : s.view.source it sel = some v) : v.length ≤ 520 := by
  obtain ⟨_, owns⟩ := h.ownership
  simp only [Machine.source] at got
  split at got
  · cases got; apply owns.named
  split at got
  · cases got; simp
  split at got
  · cases got; simp; omega
  split at got
  · cases it <;> cases got; simp
  · contradiction

def toAlt (s : Resident) (it : Option Nat) (sel : UInt8) : Option Resident := do
  let v ← s.view.source it sel
  let p ← s.debit (units v.length)
  guard (p.store.mainCount + p.store.altCount < 1000 ∧ v.length ≤ 520)
  return {p with store := p.store.push true v}

theorem toAlt_body {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (sel : UInt8) :
    Option.Rel (Agree ctx budget) (s.toAlt frame.ordinals.head? sel) (policy ctx frame pc 0 [0x19,sel] s.view) := by
  rw [CPolicyStack.toalt_policy]
  unfold toAlt
  cases got : s.view.source frame.ordinals.head? sel with
  | none => exact .none
  | some v =>
    have width := bounded_source h _ _ got
    have total : s.view.stack.length + s.view.alt.length = s.store.mainCount + s.store.altCount := by
      simp [view, Store.view, Store.mainIds, Store.altIds]
    simp only [bind, Option.bind_some, total, ← debit_view]
    cases charged : s.debit (units v.length) with
    | none => by_cases room : s.store.mainCount + s.store.altCount < 1000 <;>
        simp [room, guard, failure]
    | some p =>
      have paid := debit_valid h charged
      have store : p.store = s.store := by unfold debit at charged; split at charged <;> cases charged; rfl
      by_cases room : s.store.mainCount + s.store.altCount < 1000
      · have space : p.store.mainCount + p.store.altCount < 1000 := store ▸ room
        simp [store, room, width, guard]
        obtain ⟨free, owns⟩ := h.ownership
        refine ⟨⟨⟨_, Store.push_valid owns true v room width⟩, paid.cursorFits, paid.budgetEq, paid.cacheAgrees⟩, ?_⟩
        unfold view
        rw [Store.push_view owns true v room]
        simp [store]
      · simp [store, room, guard, failure]

def fromAlt (s : Resident) (dst : Nat) : Option Resident := do
  guard (0 < s.store.altCount)
  let v := s.store.value s.store.altId
  let popped := {s with store := s.store.popAlt}
  let paid ← popped.debit (units v.length)
  paid.write dst v

theorem fromAlt_body {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc dst : Nat) :
    Option.Rel (Agree ctx budget) (s.fromAlt dst) (policy ctx frame pc dst [0x1a] s.view) := by
  rw [CPolicyStack.fromalt_policy]
  obtain ⟨free, owns⟩ := h.ownership
  by_cases present : 0 < s.store.altCount
  · let p := {s with store := s.store.popAlt}
    let v := s.store.value s.store.altId
    have valid : p.Valid ctx budget :=
      ⟨⟨_, Store.popAlt_valid owns present⟩, h.cursorFits, h.budgetEq, h.cacheAgrees⟩
    have parts := Store.popAlt_view owns present
      ({stream := s.input.drop s.cursor, work := s.remaining, site := s.cache.site.toNat, curve := s.curve} : Machine)
    have hv : s.view.alt = v :: p.view.alt := parts.1
    simp only [fromAlt, present, guard, if_true, pure, bind, Option.bind_some, hv]
    change Option.Rel _ ((p.debit (units v.length)).bind _) _
    by_cases funds : units v.length ≤ s.remaining
    · let paid := {p with remaining := p.remaining - units v.length, spent := p.spent + units v.length}
      have hp : p.debit (units v.length) = some paid := if_pos funds
      have hl : s.view.debit (units v.length) = some {s.view with work := s.remaining - units v.length} :=
        if_pos funds
      rw [hp, hl]
      exact write_agree (debit_valid valid hp) dst v
    · have hp : p.debit (units v.length) = none := if_neg funds
      have hl : s.view.debit (units v.length) = none := if_neg funds
      rw [hp, hl]
      exact .none
  · have zero : s.store.altCount = 0 := by omega
    simp [fromAlt, guard, failure, view, Store.view, Store.altIds, zero]

theorem toAlt_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (sel : UInt8) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m)
      ((s.debit 1).bind fun p => p.toAlt frame.ordinals.head? sel)
      (execInstr ctx frame (.op pc 0xb0 [0x19,sel]) s.view) := by
  change Option.Rel _ _ ((s.view.debit 1).bind fun m => policy ctx frame pc 0 [0x19,sel] m)
  rw [← debit_view]
  cases paid : s.debit 1 with
  | none => exact .none
  | some p => exact toAlt_body (debit_valid h paid) frame pc sel

theorem fromAlt_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header : UInt8) (family : header.toNat / 16 = 11) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m)
      ((s.debit 1).bind fun p => p.fromAlt (header.toNat % 16))
      (execInstr ctx frame (.op pc header [0x1a]) s.view) := by
  simp only [execInstr, family, if_true, ← debit_view]
  cases paid : s.debit 1 with
  | none => exact .none
  | some p => exact fromAlt_body (debit_valid h paid) frame pc _

end Resident
end RegScript.Native
