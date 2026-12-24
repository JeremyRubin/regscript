import RegScript.CSource.Directory.CursorStorage
import RegScript.BankInit
import RegScript.CSource.Directory.Control

namespace RegScript.CSource.DeclaredWorkspace
open BankStorage

-- Use the storage field proofs below without unfolding the release table.
attribute [local irreducible] DequeControl.plan

def layout := DequeControl.plan.storage

/-- A backed resident workspace has the register cells followed by any
preallocated stack cells. malloc supplies a fresh allocation if needed. -/
structure Workspace where
  residentSlots : Nat
  cellWidth : Nat
  width : cellWidth = 520
  resident : Arena
  malloc : Nat → Option Arena

def Workspace.available (w : Workspace) : Prop :=
  ∀ n ≤ 520000, 0 < n → ∃ m, w.malloc n = some m

def allocate (w : Workspace) (arrays : Bool) (n : Nat) : Option Arena :=
  match layout.allocate arrays with
  | .zero => (w.malloc n).map fun _ _ => 0
  | .fresh => w.malloc n

/-- Direct storage selection, including the separate array guard even
when the resident cells have room. Allocation failure returns none. -/
def backing (w : Workspace) (arrays : Bool) (size : Nat) : Option Arena :=
  let capacity := (w.residentSlots - layout.registers) * w.cellWidth
  if layout.owns arrays (decide (size > capacity)) then
    allocate w arrays size
  else some fun i => w.resident (layout.registers*w.cellWidth + i)

theorem plan_bounds {bs : List ReleaseDirectory.Bank} {base last : Nat}
    (plan : ReleaseDirectory.Plan base bs last) :
    base ≤ last ∧ last ≤ 520000 ∧ (bs.any ReleaseDirectory.Bank.array → 0 < last) := by
  induction bs generalizing base with
  | nil => simp [ReleaseDirectory.Plan] at plan; simp [plan.1, plan.2]
  | cons b bs ih =>
    obtain ⟨off, admitted, rest⟩ := plan
    obtain ⟨lo, hi, _⟩ := ih rest
    have stride : 0 < b.stride := by
      rw [← admitted.2.2.2.1]
      exact Nat.add_pos_left admitted.1 _
    have positive := Nat.mul_pos stride admitted.2.2.1
    unfold ReleaseDirectory.Bank.endOffset at lo
    exact ⟨by omega, hi, by intro; omega⟩

/-- An omitted table selects a queue with 1,000 slots. The C bank
allocation holds the payloads only. Lengths live in the workspace. -/
def arenaBytes (d : ReleaseDirectory.Directory) : Nat :=
  if d.banks.isEmpty then 520000 else d.bankBytes

/-- The table semantics address an interleaved view of the two arrays.
Only the default queue needs this view; explicit banks store length
prefixes directly in the allocated bytes. -/
def viewBytes (d : ReleaseDirectory.Directory) : Nat :=
  if d.banks.isEmpty then 522000 else d.bankBytes

def descriptors (d : ReleaseDirectory.Directory) : List ReleaseDirectory.Bank :=
  if d.banks.isEmpty then [⟨0,1000,520,522,0⟩] else d.banks

/-- The default queue uses native uint16_t lengths. Model the length
words by their low and high digits, independent of host byte order. -/
def defaultView (payload lengths : Arena) : Arena := fun i =>
  if i%522 < 2 then lengths (2*(i/522) + i%522)
  else payload (520*(i/522) + (i%522-2))

def payloadOf (m : Arena) : Arena := fun i => m (522*(i/520)+2+i%520)
def lengthsOf (m : Arena) : Arena := fun i => m (522*(i/2)+i%2)

/-- The same view is available after arbitrary stores. No two logical
bytes alias, and the slot metadata takes no payload capacity. -/
theorem default_roundtrip (m : Arena) :
    defaultView (payloadOf m) (lengthsOf m) = m := by
  funext i
  unfold defaultView payloadOf lengthsOf
  split <;> congr 1 <;> omega

theorem default_payload (payload lengths : Arena) (slot byte : Nat)
    (live : slot < 1000) (inside : byte < 520) :
    defaultView payload lengths (522*slot+2+byte) = payload (520*slot+byte) ∧
      520*slot+byte < 520000 := by
  unfold defaultView
  rw [if_neg (by omega)]
  exact ⟨congrArg payload (by omega),by omega⟩

theorem default_length (payload lengths : Arena) (slot byte : Nat)
    (live : slot < 1000) (inside : byte < 2) :
    defaultView payload lengths (522*slot+byte) = lengths (2*slot+byte) ∧
      2*slot+byte < 2000 := by
  unfold defaultView
  rw [if_pos (by omega)]
  exact ⟨congrArg lengths (by omega),by omega⟩

/-- Initially all default slots are dead, so prior lengths are immaterial. -/
def storageView (d : ReleaseDirectory.Directory) (m : Arena) : Arena :=
  if d.banks.isEmpty then defaultView m (fun _ => 0) else m

def table (d : ReleaseDirectory.Directory) (m : Arena) :=
  DeclaredBanks.Table.fresh (storageView d m) (descriptors d)

theorem initial_view (m : Arena) (d : ReleaseDirectory.Directory) :
    (table d m).view = ReleaseInterpreter.initialBanks d.banks := by
  rw [table,DeclaredBanks.fresh_view]
  unfold descriptors
  cases d.banks <;> rfl

theorem allocation_bounds {program : Bytes} {d : ReleaseDirectory.Directory} {cost : Nat}
    (ok : ReleaseDirectory.parse program = some (d,cost)) :
    arenaBytes d ≤ 520000 ∧ (d.banks.any ReleaseDirectory.Bank.array → 0 < arenaBytes d) := by
  have h := (plan_bounds (ReleaseDirectory.parse_plan ok)).2
  unfold arenaBytes
  split
  · exact ⟨Nat.le_refl _, fun _ => by decide⟩
  · exact h

theorem backing_exists {program : Bytes} {d : ReleaseDirectory.Directory} {cost : Nat}
    (ok : ReleaseDirectory.parse program = some (d,cost)) (w : Workspace) (available : w.available) :
    ∃ arena, backing w (d.banks.any ReleaseDirectory.Bank.array) (arenaBytes d) = some arena := by
  have owns : layout.owns = fun a b => a || b := DequeControl.owns_eq
  obtain ⟨bound,pos⟩ := allocation_bounds ok
  simp only [backing, owns, Bool.or_eq_true, decide_eq_true_eq]
  split
  · rename_i more
    have nonzero : 0 < arenaBytes d := more.elim pos (by omega)
    exact by
      obtain ⟨m,h⟩ := available _ bound nonzero
      cases choice : layout.allocate (d.banks.any ReleaseDirectory.Bank.array) <;> simp [allocate, choice, h]
  · exact ⟨_,rfl⟩

/-- For a live array the wrapper itself provides the zero bytes. The
bank model need not repair an uninitialized allocation. -/
theorem array_zero {w : Workspace} {bytes : Nat} {arena : Arena}
    (got : backing w true bytes = some arena) : arena = fun _ => 0 := by
  have owns : layout.owns true = fun _ => true := congrFun DequeControl.owns_eq true
  have zero : layout.allocate true = .zero := congrFun DequeControl.allocate_eq true
  simp [backing, owns, allocate, zero, Option.map_eq_some_iff] at got
  obtain ⟨_, _, rfl⟩ := got
  rfl

/-- An array-backed table already has the bytes of a fresh table.
The table projection cannot conceal a missing zero initialization. -/
theorem backed_table {w : Workspace} {bytes : Nat} {arena : Arena}
    {banks : List ReleaseDirectory.Bank}
    (good : backing w (banks.any ReleaseDirectory.Bank.array) bytes = some arena) :
    (⟨arena, banks.map DeclaredBanks.descriptor⟩ : DeclaredBanks.Table) =
      DeclaredBanks.Table.fresh arena banks := by
  unfold DeclaredBanks.Table.fresh
  split
  · rename_i arrays
    rw [arrays] at good
    rw [array_zero good]
  · rfl

end RegScript.CSource.DeclaredWorkspace
