import RegScript.NativeSegments
import RegScript.NativeCache
import RegScript.Refinement
import RegScript.CRead

namespace RegScript.Native
open VM

/-- Logical contents of the resident C machine at instruction boundaries.
The cursor is absolute in the immutable witness allocation. -/
structure Resident where
  store : Store
  input : Bytes
  cursor : Nat
  spent : Nat
  remaining : Nat
  cache : DigestCache
  curve : Domain

namespace Resident

def view (s : Resident) : Machine :=
  s.store.view {stream := s.input.drop s.cursor, work := s.remaining, site := s.cache.site.toNat, curve := s.curve}

structure Valid (s : Resident) (ctx : Context) (budget : UInt32) : Prop where
  ownership : ∃ free, s.store.Valid free
  cursorFits : s.cursor ≤ s.input.length
  budgetEq : s.spent + s.remaining = budget.toNat
  cacheAgrees : s.cache.Agrees ctx

def initial (input : Bytes) (budget : UInt32) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (digests : Fin 7 → Bytes) : Resident :=
  ⟨Store.initial lengthAt order payload, input, 0, 0, budget.toNat,
    ⟨0xffffffff, 0, digests⟩, .named 1⟩

theorem initial_valid (input : Bytes) (budget : UInt32) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (digests : Fin 7 → Bytes) (ctx : Context) :
    (initial input budget lengthAt order payload digests).Valid ctx budget :=
  ⟨⟨[], Store.initial_valid ..⟩, Nat.zero_le _, Nat.zero_add _, DigestCache.empty_agrees 0xffffffff digests ctx⟩

theorem initial_view (input : Bytes) (budget : UInt32) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (digests : Fin 7 → Bytes) :
    (initial input budget lengthAt order payload digests).view =
      ({stream := input, work := budget.toNat} : Machine) := rfl

def debit (s : Resident) (n : Nat) : Option Resident :=
  if n ≤ s.remaining then some {s with remaining := s.remaining - n, spent := s.spent + n}
  else none

theorem debit_view (s : Resident) (n : Nat) :
    (s.debit n).map view = s.view.debit n := by
  by_cases h : n ≤ s.remaining <;> simp [debit, Machine.debit, view, Store.view, h]

theorem debit_valid {s t : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    {n : Nat} (paid : s.debit n = some t) : t.Valid ctx budget := by
  unfold debit at paid
  split at paid <;> cases paid
  exact ⟨h.ownership, h.cursorFits, by have := h.budgetEq; dsimp; omega, h.cacheAgrees⟩

def write (s : Resident) (dst : Nat) (v : Bytes) : Option Resident :=
  (s.store.write dst v).map fun store => {s with store}

theorem write_view {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (dst : Nat) (bytes : Bytes) : (s.write dst bytes).map view = s.view.write dst bytes := by
  obtain ⟨free, owns⟩ := h.ownership
  simpa [write, Option.map_map, Function.comp_def, view] using
    Store.write_eq owns dst bytes {stream := s.input.drop s.cursor, work := s.remaining, site := s.cache.site.toNat, curve := s.curve}

theorem write_valid {s t : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    {dst : Nat} {v : Bytes} (ok : s.write dst v = some t) : t.Valid ctx budget := by
  obtain ⟨free, owns⟩ := h.ownership
  cases out : s.store.write dst v with
  | none => simp [write, out] at ok
  | some next =>
    simp [write, out] at ok
    subst t
    exact ⟨⟨_, Store.write_valid owns out⟩, h.cursorFits, h.budgetEq, h.cacheAgrees⟩

/-- Source READ guard followed by cursor advance and the shared destination
write. Covers all fifteen registers and a pushed stack cell. -/
def read (s : Resident) (dst count : UInt8) : Option Resident := do
  guard (s.remaining ≠ 0 ∧ count ≠ 0 ∧ count.toNat ≤ s.input.length - s.cursor)
  let bytes := (s.input.drop s.cursor).take count.toNat
  let advanced := {s with cursor := s.cursor + count.toNat, spent := s.spent + 1, remaining := s.remaining - 1}
  advanced.write dst.toNat bytes

theorem read_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header count : UInt8) (op : header.toNat < 16) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (s.read header count) (execInstr ctx frame (.op pc header [count]) s.view) := by
  have width : count.toNat ≤ 520 := by have := count.toNat_lt; omega
  have avail : s.view.stream.length = s.input.length - s.cursor := by simp [view, Store.view]
  simp only [execInstr, Nat.div_eq_of_lt op, base, Nat.mod_eq_of_lt op]
  by_cases work : s.remaining ≠ 0
  · have fund : 1 ≤ s.view.work := by change 1 ≤ s.remaining; omega
    by_cases ready : count ≠ 0 ∧ count.toNat ≤ s.input.length - s.cursor
    · obtain ⟨pos, fits⟩ := ready
      let t := {s with cursor := s.cursor + count.toNat, spent := s.spent + 1, remaining := s.remaining-1}
      have ok : t.Valid ctx budget := ⟨h.ownership, by have := h.cursorFits; dsimp [t]; omega,
        by have := h.budgetEq; dsimp [t]; omega, h.cacheAgrees⟩
      have enough : count.toNat ≤ s.view.stream.length := avail ▸ fits
      simp [read, work, pos, fits, Machine.debit, fund, guard, Machine.read, enough, width]
      have same : t.view = {s.view with stream := s.view.stream.drop count.toNat, work := s.view.work - 1} := by
        simp [t, view, Store.view, List.drop_drop]
      have eq := write_view ok header.toNat (s.view.stream.take count.toNat)
      rw [same] at eq
      change Option.Rel _ (t.write header.toNat (s.view.stream.take count.toNat)) _
      rw [← eq]
      cases result : t.write header.toNat (s.view.stream.take count.toNat) with
      | none => exact .none
      | some n => exact .some ⟨write_valid ok result, rfl⟩
    · by_cases pos : count = 0
      · simp [read, work, pos, Machine.debit, fund, guard, failure]
      · have short : ¬count.toNat ≤ s.input.length - s.cursor := by grind
        simp [read, work, pos, short, Machine.debit, fund, Machine.read, width, avail,
          guard, failure]
  · have no : ¬1 ≤ s.view.work := by change ¬1 ≤ s.remaining; omega
    simp [read, work, Machine.debit, no, guard, failure]

/-- The SIGHASH body charges even on a cache hit and can push its digest
into either a newly allocated or recycled stack cell. -/
def sighash (s : Resident) (ctx : Context) (header flag : UInt8) : Option Resident := do
  let paid ← s.debit 25
  let (bytes, cache) ← paid.cache.fetch ctx flag
  let written ← paid.write (header.toNat % 16) bytes
  return {written with cache}

theorem sighash_body {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (it : Option Nat) (header flag : UInt8) (family : header.toNat / 16 = 13) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (s.sighash ctx header flag) (base ctx it header [flag] s.view) := by
  rw [← DigestCache.sighash_eq h.cacheAgrees s.view rfl it header flag family]
  simp only [sighash, DigestCache.sighash, ← debit_view]
  cases paid : s.debit 25 with
  | none => exact .none
  | some p =>
    have ok := debit_valid h paid
    have cache : p.cache = s.cache := by unfold debit at paid; split at paid <;> cases paid; rfl
    simp only [Option.map_some, bind, Option.bind_some, cache]
    cases got : s.cache.fetch ctx flag with
    | none => exact .none
    | some pair =>
      rcases pair with ⟨bytes, cache'⟩
      simp only [Option.bind_some, ← write_view ok]
      cases out : p.write (header.toNat % 16) bytes with
      | none => exact .none
      | some next =>
        have hv := write_valid ok out
        have same : next.cache = s.cache := by
          unfold write at out
          cases store : p.store.write (header.toNat % 16) bytes <;> simp [store] at out
          subst next
          exact cache
        have site : cache'.site = next.cache.site := same ▸ DigestCache.fetch_site got
        apply Option.Rel.some
        exact ⟨⟨hv.ownership, hv.cursorFits, hv.budgetEq, DigestCache.fetch_agrees h.cacheAgrees got⟩,
          by simp [view, site]⟩

def selectSite (s : Resident) (site : UInt32) := {s with cache := s.cache.select site}

theorem selectSite_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (site : UInt32) : (s.selectSite site).Valid ctx budget ∧
    (s.selectSite site).view = {s.view with site := site.toNat} := by
  refine ⟨⟨h.ownership, h.cursorFits, h.budgetEq, DigestCache.select_agrees h.cacheAgrees site⟩, ?_⟩
  by_cases equal : site = s.cache.site <;> simp [selectSite, DigestCache.select, equal, view, Store.view]

/-- Straight-line fragment for which both the dispatch and the operands
run against this physical state relation. -/
inductive Word where
  | read (dst : Fin 16) (count : UInt8)
  | sighash (dst : Fin 16) (flag : UInt8)

def Word.instr (pc : Nat) : Word → Wire.Instr
  | .read dst n => .op pc (UInt8.ofNat dst.val) [n]
  | .sighash dst flag => .op pc (UInt8.ofNat (208 + dst.val)) [flag]

def Word.run (ctx : Context) (s : Resident) : Word → Option Resident
  | .read dst n => s.read (UInt8.ofNat dst.val) n
  | .sighash dst flag => (s.debit 1).bind fun paid => paid.sighash ctx (UInt8.ofNat (208 + dst.val)) flag

theorem Word.step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (word : Word) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (word.run ctx s) (execInstr ctx frame (word.instr pc) s.view) := by
  cases word with
  | read dst n =>
    have small : dst.val < 256 := by omega
    exact read_step h frame pc _ _ (by rw [UInt8.toNat_ofNat_of_lt' small]; exact dst.isLt)
  | sighash dst flag =>
    have small : 208 + dst.val < 256 := by omega
    have family : (UInt8.ofNat (208 + dst.val)).toNat / 16 = 13 := by
      rw [UInt8.toNat_ofNat_of_lt' small]; omega
    simp only [run, instr, execInstr, family, Nat.reduceEqDiff, if_false, ← debit_view]
    cases paid : s.debit 1 with
    | none => exact .none
    | some state => exact sighash_body (debit_valid h paid) _ _ _ family

/-- Compose arbitrary interleavings in one live workspace, including
repeated digest-cache hits and pushes into recycled slots. -/
theorem run_words {ctx : Context} {budget : UInt32} (frame : ExecFrame)
    (code : List (Nat × Word)) {s : Resident} (h : s.Valid ctx budget) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (code.foldlM (fun st w => w.2.run ctx st) s)
      (execCode ctx frame (code.map fun w => w.2.instr w.1) s.view) := by
  induction code generalizing s with
  | nil => exact .some ⟨h, rfl⟩
  | cons first tail ih =>
    simp only [List.foldlM_cons, List.map_cons, execCode]
    apply Refinement.bind_related (first.2.step h frame first.1)
    rintro next _ ⟨ok, rfl⟩
    exact ih ok

def finish (s : Resident) : Option VM.Result :=
  if s.cursor = s.input.length ∧ s.store.mainCount = 0 ∧ s.store.altCount = 0 then
    some (.normal s.remaining)
  else none

theorem finish_view {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget) :
    s.finish = VM.finish s.view := by
  simp only [finish, VM.finish, view, Store.view, Bool.and_eq_true, List.isEmpty_iff_length_eq_zero,
    List.length_drop, Store.mainIds, Store.altIds, List.length_map, List.length_reverse,
    List.length_range, List.length_range']
  have := h.cursorFits
  have atEnd : s.input.length - s.cursor = 0 ↔ s.cursor = s.input.length := by omega
  simp [atEnd, and_assoc]

end Resident
end RegScript.Native
