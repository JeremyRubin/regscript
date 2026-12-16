import RegScript.BatchScratch
import RegScript.BankInit

namespace RegScript.CSource.DeclaredWorkspace
open BankStorage
open Lean Elab Term

private def wrapper := r#"static _Bool run_deque_program(Machine *m, RsSpan program) {
    Reader reader = {program, 0};
    Deques d = {0};
    DequeRoutine defs[DEFINITION_COUNT];
    m->deques = &d;
    RsSpan main;
    if (!deque_layout(m, &reader, &d.bank_bytes) || !deque_definitions(m, &reader, defs) || !rs_take(&reader, program.len - reader.pos, &main))
        return 0;
    Outcome status = walk(m, main, 1, NULL);
    if (status != COMPLETE)
        return status == SUCCESS_MARKER;
    memset(m->w->length, 0, RS_REGISTERS * sizeof (m->w->length[0]));
    size_t cursor_bytes = sizeof(uint32_t) * d.max_cursors;
    size_t size = cursor_bytes + d.bank_bytes;
    RsWorkspace *w = m->w;
    size_t reserve = (size_t)(w->resident_slots - RS_REGISTERS) * w->cell_width;
    uint8_t *owned = NULL;
    uint8_t *storage = w->payload + RS_REGISTERS * w->cell_width;
    if (d.has_arrays || size > reserve) {
        owned = d.has_arrays ? calloc(1, size) : malloc(size);
        if (!owned) {
            w->error = RS_WORKSPACE_ALLOCATION;
            return 0;
        }
        storage = owned;
    }
    d.ages = storage;
    d.arena = storage + cursor_bytes;
    _Bool ok = walk(m, main, 0, NULL) == COMPLETE && m->stream.pos == m->stream.bytes.len;
    free(owned);
    return ok;
}"#

private def checkWrapper (file : String) : IO Nat := do
  let original ← clangDefinition "run_deque_program" file "verify.c" #["-D_FORTIFY_SOURCE=0"]
  let count ← clangEnum "MAX_ROUTINES" file
  unless (original.replace "((void *)0)" "NULL") == (wrapper.replace "DEFINITION_COUNT" (toString count)) do
    throw <| IO.userError s!"unsupported run_deque_program: {original}"
  clangEnum "RS_REGISTERS" file

elab "declaredRegisters!" : term => do return mkNatLit (← checkWrapper (← getFileName))

private def registers : Nat := declaredRegisters!

/-- A backed resident workspace has the register cells followed by any
preallocated stack cells. malloc supplies a fresh allocation if needed. -/
structure Workspace where
  residentSlots : Nat
  cellWidth : Nat
  resident : Arena
  malloc : Nat → Option Arena

/-- Allocation failure is a host resource error. A successful environment
supplies only allocations actually requested by bounded RegScript programs. -/
def Workspace.available (w : Workspace) : Prop :=
  ∀ n ≤ 520000, 0 < n → ∃ m, w.malloc n = some m

/-- calloc supplies a fresh zero allocation. The capacity check selects
the shared workspace only for scripts that start with all banks empty. -/
def Workspace.forBanks (w : Workspace) (banks : List ReleaseDirectory.Bank) : Workspace :=
  if banks.any ReleaseDirectory.Bank.array then
    {w with residentSlots := registers, malloc := fun n => (w.malloc n).map fun _ _ => 0}
  else w

theorem Workspace.forBanks_available (w : Workspace) (banks : List ReleaseDirectory.Bank)
    (ok : w.available) : (w.forBanks banks).available := by
  intro n bound pos
  obtain ⟨arena,got⟩ := ok n bound pos
  cases h : banks.any ReleaseDirectory.Bank.array <;> simp [Workspace.forBanks,h,got]

def reserve (w : Workspace) (cursors bankBytes : Nat) : Option Arena :=
  let ageBytes := 4*cursors
  let size := ageBytes + bankBytes
  let reserveBytes := (w.residentSlots-registers)*w.cellWidth
  if size > reserveBytes then
    (w.malloc size).map fun m i => m (ageBytes+i)
  else some fun i => w.resident (registers*w.cellWidth + ageBytes+i)

theorem reserve_exists (w : Workspace) (available : w.available) {cs bytes : Nat}
    (bounded : 4*cs + bytes ≤ 520000) : ∃ arena, reserve w cs bytes = some arena := by
  dsimp only [reserve]
  split
  · rename_i more
    obtain ⟨m,h⟩ := available _ bounded (by omega)
    simp [h]
  · exact ⟨_,rfl⟩

/-- The source clears register lengths, then takes the shared or allocated
arena. Each byte of that arena can have arbitrary prior contents. -/
def start (w : Workspace) (d : ReleaseDirectory.Directory) (code : List ReleaseControl.Instr)
    (stream : Bytes) (balance : Nat) : Option ReleaseMachine.State := do
  let arena ← reserve (w.forBanks d.banks) (BatchScratch.peak code) d.bankBytes
  let banks := DeclaredBanks.Table.fresh arena d.banks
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
  have endOk : ∀ {bs : List ReleaseDirectory.Bank} {base last : Nat},
      ReleaseDirectory.Plan base bs last → last ≤ 520000 := by
    intro bs
    induction bs with
    | nil => exact fun h => h.2
    | cons b bs ih => exact fun h => ih h.2.2
  have ok := endOk plan
  obtain ⟨arena,good⟩ := reserve_exists (w.forBanks d.banks) (w.forBanks_available d.banks available) (by omega : 4*BatchScratch.peak code+d.bankBytes ≤ 520000)
  simp [start,good,DeclaredBanks.fresh_view]

end RegScript.CSource.DeclaredWorkspace
