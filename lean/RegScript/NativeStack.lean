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

def indexedId (s : Store) (i : Nat) := s.order (s.mainCount - 1 - i)

/-- TAKE shifts the suffix of the physical order array towards slot zero.
The last order entry and every alternate-stack entry remain untouched. -/
def takeAt (s : Store) (i : Nat) : Store :=
  let pos := s.mainCount - 1 - i
  {s with
    mainCount := s.mainCount - 1
    cells := s.cells.release (s.indexedId i)
    order := fun j => if pos ≤ j ∧ j < s.mainCount - 1 then s.order (j+1) else s.order j}

private theorem main_id (s : Store) (i : Nat) (hi : i < s.mainIds.length) :
    s.mainIds[i] = s.indexedId i := by
  simp [mainIds, List.getElem_reverse, indexedId, Nat.sub_sub]

private theorem take_main {s : Store} (i : Nat) (hi : i < s.mainCount) :
    (s.takeAt i).mainIds = s.mainIds.eraseIdx i := by
  apply List.ext_getElem
  · simp [mainIds, takeAt, List.length_eraseIdx, hi]
  · intro j hj hk
    have jlt : j < s.mainCount - 1 := by simpa [mainIds,takeAt] using hj
    rw [main_id, List.getElem_eraseIdx]
    split <;> rw [main_id]
    · simp only [indexedId, takeAt, if_pos (show s.mainCount - 1 - i ≤ s.mainCount - 1 - 1 - j ∧
        s.mainCount - 1 - 1 - j < s.mainCount - 1 by omega)]
      congr 1
      omega
    · simp only [indexedId, takeAt, if_neg (show ¬(s.mainCount - 1 - i ≤ s.mainCount - 1 - 1 - j ∧
        s.mainCount - 1 - 1 - j < s.mainCount - 1) by omega)]
      congr 1
      omega

private theorem take_alt {s : Store} {free : List Nat} (h : s.Valid free) (i : Nat) :
    (s.takeAt i).altIds = s.altIds := by
  have cap := depth_bound h
  unfold altIds
  apply List.map_congr_left
  intro pos member
  have lo := (List.mem_range'.mp member)
  change (if _ then _ else _) = s.order pos
  rw [if_neg]
  obtain ⟨j, _, hj⟩ := lo
  change pos = 1000 - s.altCount + 1 * j at hj
  omega

private theorem erase_perm {l : List α} (i : Nat) (h : i < l.length) :
    (l[i] :: l.eraseIdx i).Perm l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact .refl _
    | succ i => exact (List.Perm.swap _ _ _).trans ((ih i (by simpa using h)).cons x)

theorem takeAt_valid {s : Store} {free : List Nat} (h : s.Valid free) (i : Nat) (hi : i < s.mainCount) :
    (s.takeAt i).Valid (s.indexedId i :: free) := by
  apply valid_released (t := s.takeAt i) (id := s.indexedId i) h _ rfl rfl rfl
  rw [take_main i hi, take_alt h]
  have bound : i < s.mainIds.length := by simpa [mainIds] using hi
  rw [← main_id s i bound]
  exact (erase_perm i bound).append_right _

theorem takeAt_view {s : Store} {free : List Nat} (h : s.Valid free) (i : Nat)
    (hi : i < s.mainCount) (m : Machine) :
    (s.takeAt i).view m = {s.view m with stack := (s.view m).stack.eraseIdx i} := by
  unfold view
  rw [take_main i hi, take_alt h]
  congr 1
  change List.map s.value (List.eraseIdx s.mainIds i) = List.eraseIdx (List.map s.value s.mainIds) i
  generalize s.mainIds = ids
  induction ids generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => simp [ih i (by omega)]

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
      · simp [store, room, width, guard]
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

/-- Resolve the physical order slot and debit using the length table.
TAKE releases the slot after capturing its bytes, before the final write. -/
def indexed (s : Resident) (it : Option Nat) (dst : Nat) (take : Bool) (sel : UInt8) : Option Resident := do
  let raw ← s.view.source it sel
  let index ← CPolicyWord.decodeBits raw
  let i := index.toNat
  guard (i < s.store.mainCount)
  let id := s.store.indexedId i
  let cost := CPolicyStack.cost (UInt16.ofNat (s.store.cells.lengthAt id)) (UInt16.ofNat i) take
  let paid ← s.debit cost.toNat
  let step := if take then {paid with store := paid.store.takeAt i} else paid
  step.write dst (s.store.value id)

theorem indexed_body {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc dst : Nat) (take : Bool) (sel : UInt8) :
    Option.Rel (Agree ctx budget) (s.indexed frame.ordinals.head? dst take sel)
      (policy ctx frame pc dst [if take then 0x18 else 0x17,sel] s.view) := by
  rw [CPolicyStack.peek_take_policy]
  unfold indexed
  obtain ⟨free, owns⟩ := h.ownership
  have cap := Store.depth_bound owns
  have size : s.view.stack.length = s.store.mainCount := by simp [view, Store.view, Store.mainIds]
  cases source : s.view.source frame.ordinals.head? sel with
  | none => exact .none
  | some raw =>
    simp only [bind, Option.bind_some, CPolicyWord.decode_eq]
    cases decoded : CPolicyWord.decodeBits raw with
    | none => exact .none
    | some word =>
      let i := word.toNat
      have full : i < 2^64 := word.toNat_lt
      by_cases bound : i < s.store.mainCount
      · have sign : CPolicyArithmetic.signed word = (i : Int) := if_pos (by change i < 2^63; omega)
        have physical : i < s.store.mainIds.length := by simpa [Store.mainIds] using bound
        let id := s.store.indexedId i
        let value := s.store.value id
        have item : s.view.stack[i]? = some value := by
          rw [List.getElem?_eq_getElem (size ▸ bound)]
          change some ((s.store.mainIds.map s.store.value)[i]'(by simpa using physical)) = _
          rw [List.getElem_map, Store.main_id]
        have mem : id ∈ s.store.mainIds := by
          rw [show id = s.store.mainIds[i] from (Store.main_id s.store i physical).symm]
          exact List.getElem_mem physical
        have len := owns.live id (List.mem_append_left _ mem)
        have clen : (UInt16.ofNat (s.store.cells.lengthAt id)).toNat = value.length := by
          rw [UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)]; exact len.1.symm
        have idx : (UInt16.ofNat i).toNat = i := UInt16.toNat_ofNat_of_lt' (by change i < 65536; omega)
        simp only [Option.map_some, Option.bind_some, sign, Int.natCast_nonneg, Int.toNat_natCast,
          show word.toNat = i from rfl, bound, guard, if_true, pure, item, CPolicyStack.cost_eq,
          show s.store.indexedId i = id from rfl, clen, idx, ← debit_view]
        let charge := units value.length + if take then i else 0
        cases paid : s.debit charge with
        | none => exact .none
        | some next =>
          have valid := debit_valid h paid
          have ns : next.store = s.store := by unfold debit at paid; split at paid <;> cases paid; rfl
          cases take with
          | false => exact write_agree valid _ _
          | true =>
            let popped := {next with store := next.store.takeAt i}
            have pop : popped.Valid ctx budget := by
              obtain ⟨f, hf⟩ := valid.ownership
              exact ⟨⟨_, Store.takeAt_valid hf _ (ns ▸ bound)⟩, valid.cursorFits, valid.budgetEq, valid.cacheAgrees⟩
            have pv : popped.view = {next.view with stack := next.view.stack.eraseIdx i} := by
              obtain ⟨f, hf⟩ := valid.ownership
              exact Store.takeAt_view hf _ (ns ▸ bound) _
            change Option.Rel _ (popped.write dst value) (({next.view with stack := next.view.stack.eraseIdx i} : Machine).write dst value)
            rw [← pv]
            exact write_agree pop _ _
      · by_cases lo : i < 2^63
        · have sign : CPolicyArithmetic.signed word = (i : Int) := if_pos lo
          have miss : s.view.stack[i]? = none := List.getElem?_eq_none (by omega)
          simp [sign, show word.toNat = i from rfl, guard, bound, failure, miss]
        · have neg : ¬0 ≤ CPolicyArithmetic.signed word := by
            rw [CPolicyArithmetic.signed, if_neg lo]; omega
          simp [guard, neg, show word.toNat = i from rfl, bound, failure]

theorem indexed_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header sel : UInt8) (take : Bool) (family : header.toNat / 16 = 11) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m)
      ((s.debit 1).bind fun p => p.indexed frame.ordinals.head? (header.toNat % 16) take sel)
      (execInstr ctx frame (.op pc header [if take then 0x18 else 0x17,sel]) s.view) := by
  simp only [execInstr, family, if_true, ← debit_view]
  cases paid : s.debit 1 with
  | none => exact .none
  | some p => exact indexed_body (debit_valid h paid) frame pc _ take sel

end Resident
end RegScript.Native
