import RegScript.CSource.Batch.Scratch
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
def backing (w : Workspace) (arrays : Bool) (cursors bankBytes : Nat) : Option Arena :=
  let ages := layout.cursorWidth * cursors
  let size := ages + bankBytes
  let capacity := (w.residentSlots - layout.registers) * w.cellWidth
  if layout.owns arrays (decide (size > capacity)) then
    (allocate w arrays size).map fun m i => m (ages+i)
  else some fun i => w.resident (layout.registers*w.cellWidth + ages+i)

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

private theorem backing_exists (w : Workspace) (available : w.available) {cs bytes : Nat}
    {banks : List ReleaseDirectory.Bank} (plan : ReleaseDirectory.Plan 0 banks bytes)
    (bounded : 4*cs + bytes ≤ 520000) :
    ∃ arena, backing w (banks.any ReleaseDirectory.Bank.array) cs bytes = some arena := by
  have owns : layout.owns = fun a b => a || b := DequeControl.owns_eq
  have width : layout.cursorWidth = 4 := DequeControl.dimensions.2
  simp only [backing, owns, width, Bool.or_eq_true, decide_eq_true_eq]
  split
  · rename_i more
    have pos : 0 < 4*cs + bytes := by
      rcases more with flag | overflow
      · have := (plan_bounds plan).2.2 flag
        omega
      · omega
    obtain ⟨m,h⟩ := available _ bounded pos
    cases choice : layout.allocate (banks.any ReleaseDirectory.Bank.array) <;> simp [allocate, choice, h]
  · exact ⟨_,rfl⟩

/-- For a live array the wrapper itself provides the zero bytes. The
bank model need not repair an uninitialized allocation. -/
theorem array_zero {w : Workspace} {cursors bytes : Nat} {arena : Arena}
    (got : backing w true cursors bytes = some arena) : arena = fun _ => 0 := by
  have owns : layout.owns true = fun _ => true := congrFun DequeControl.owns_eq true
  have zero : layout.allocate true = .zero := congrFun DequeControl.allocate_eq true
  simp [backing, owns, allocate, zero, Option.map_eq_some_iff] at got
  obtain ⟨_, _, rfl⟩ := got
  rfl

/-- An array-backed table already has the bytes of a fresh table.
The table projection cannot conceal a missing zero initialization. -/
theorem backed_table {w : Workspace} {cursors bytes : Nat} {arena : Arena}
    {banks : List ReleaseDirectory.Bank}
    (good : backing w (banks.any ReleaseDirectory.Bank.array) cursors bytes = some arena) :
    (⟨arena, banks.map DeclaredBanks.descriptor⟩ : DeclaredBanks.Table) =
      DeclaredBanks.Table.fresh arena banks := by
  unfold DeclaredBanks.Table.fresh
  split
  · rename_i arrays
    rw [arrays] at good
    rw [array_zero good]
  · rfl

/-- Start from the allocated bytes themselves. A deque-only program
can safely reuse storage with arbitrary prior contents. -/
def start (w : Workspace) (d : ReleaseDirectory.Directory) (code : List ReleaseControl.Instr)
    (stream : Bytes) (balance : Nat) : Option ReleaseMachine.State := do
  let arena ← backing w (d.banks.any ReleaseDirectory.Bank.array) (BatchScratch.peak code) d.bankBytes
  let banks : DeclaredBanks.Table := ⟨arena, d.banks.map DeclaredBanks.descriptor⟩
  return {banks := banks.view, stream, remaining := balance}

theorem start_eq {program : Bytes} {d : ReleaseDirectory.Directory} {cost : Nat}
    (admitted : ReleaseDirectory.parse program = some (d,cost)) (w : Workspace)
    (available : w.available) (stream : Bytes) (balance : Nat) (code : List ReleaseControl.Instr)
    (scan : ReleaseControl.scan d false d.main = .code code) :
    start w d code stream balance =
      some {banks := d.banks.map ReleaseInterpreter.freshBank,stream, remaining := balance} := by
  have bound := BatchScratch.scan_bound d false d.main.length 0 ⟨0,0⟩ d.main [] code scan
    (by simp [BatchScratch.peak])
  have plan := ReleaseDirectory.parse_plan admitted
  have ok := (plan_bounds plan).2.1
  obtain ⟨arena,good⟩ := backing_exists w available plan
    (by omega : 4 * BatchScratch.peak code + d.bankBytes ≤ 520000)
  simp [start, good, backed_table good, DeclaredBanks.fresh_view]

end RegScript.CSource.DeclaredWorkspace
