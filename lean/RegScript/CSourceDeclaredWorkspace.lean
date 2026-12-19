import RegScript.BatchScratch
import RegScript.BankInit
import RegScript.CSource.Directory.Control

namespace RegScript.CSource.DeclaredWorkspace
open BankStorage
private def layout := DequeControl.plan.storage

/-- A backed resident workspace has the register cells followed by any
preallocated stack cells. malloc supplies a fresh allocation if needed. -/
structure Workspace where
  residentSlots : Nat
  cellWidth : Nat
  resident : Arena
  malloc : Nat → Option Arena

def Workspace.available (w : Workspace) : Prop :=
  ∀ n ≤ 520000, 0 < n → ∃ m, w.malloc n = some m

private def allocate (w : Workspace) (arrays : Bool) (n : Nat) : Option Arena :=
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

/-- The physical cursor model sees an allocator and a single reserve.
For a forced allocation, withhold the resident cells from that model. -/
def Workspace.forBanks (w : Workspace) (banks : List ReleaseDirectory.Bank) : Workspace :=
  let arrays := banks.any ReleaseDirectory.Bank.array
  {w with
    residentSlots := if layout.owns arrays false then layout.registers else w.residentSlots
    malloc := allocate w arrays}

def reserve (w : Workspace) (cursors bankBytes : Nat) : Option Arena :=
  let ageBytes := layout.cursorWidth*cursors
  let size := ageBytes + bankBytes
  let reserveBytes := (w.residentSlots-layout.registers)*w.cellWidth
  if size > reserveBytes then
    (w.malloc size).map fun m i => m (ageBytes+i)
  else some fun i => w.resident (layout.registers*w.cellWidth + ageBytes+i)

private theorem plan_bounds {bs : List ReleaseDirectory.Bank} {base last : Nat}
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

/-- An admitted array always occupies a positive number of bytes. Thus
the cursor model and the actual guard agree even at exact capacity. -/
theorem reserve_agrees (w : Workspace) (cursors : Nat) {banks bytes}
    (plan : ReleaseDirectory.Plan 0 banks bytes) :
    reserve (w.forBanks banks) cursors bytes =
      backing w (banks.any ReleaseDirectory.Bank.array) cursors bytes := by
  have owns : layout.owns = fun a b => a || b := DequeControl.owns_eq
  cases flag : banks.any ReleaseDirectory.Bank.array with
  | false => simp [reserve, Workspace.forBanks, flag, backing, owns]
  | true =>
    have pos := (plan_bounds plan).2.2 flag
    have more : 0 < layout.cursorWidth*cursors + bytes := by omega
    simp [reserve, Workspace.forBanks, flag, backing, owns, more]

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

/-- Start from the allocated bytes themselves. A deque-only program
can safely reuse storage with arbitrary prior contents. -/
def start (w : Workspace) (d : ReleaseDirectory.Directory) (code : List ReleaseControl.Instr)
    (stream : Bytes) (balance : Nat) : Option ReleaseMachine.State := do
  let arena ← reserve (w.forBanks d.banks) (BatchScratch.peak code) d.bankBytes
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
  have fresh : (⟨arena, d.banks.map DeclaredBanks.descriptor⟩ : DeclaredBanks.Table) =
      DeclaredBanks.Table.fresh arena d.banks := by
    unfold DeclaredBanks.Table.fresh
    split
    · rename_i arrays
      rw [arrays] at good
      rw [array_zero good]
    · rfl
  simp [start, reserve_agrees w _ plan, good, fresh, DeclaredBanks.fresh_view]

end RegScript.CSource.DeclaredWorkspace
