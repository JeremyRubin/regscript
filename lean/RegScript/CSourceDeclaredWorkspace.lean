import RegScript.BatchScratch
import RegScript.BankInit
import RegScript.BatchSource

namespace RegScript.CSource.DeclaredWorkspace
open BankStorage
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Batch (runDequeProgram directory)

/- The typed wrapper fixes the order of directory admission, scanning,
allocation, execution and cleanup. Only the workspace section is interpreted
here. The two walks are modeled by DeclaredBody. -/
namespace IR

private def call (name result args : String) (xs : List Expr) : Expr :=
  .call result (.convert .function (result ++ " (*)(" ++ args ++ ")")
    (.fn name (result ++ " (" ++ args ++ ")"))) xs

private def m := Expr.load (.param "m" "Machine *")
private def reader := Expr.unary "&" "Reader *" (.var "reader" "Reader")
private def d := Expr.var "d" "Deques"
private def main := Expr.var "main" "RsSpan"
private def status := Expr.convert .integral "unsigned int" (.load (.var "status" "Outcome"))
private def code (s : String) := Expr.convert .integral "unsigned int" (.enumVal s)
private def walk (scan : Expr) := call "walk" "Outcome" "Machine *, RsSpan, _Bool, Layout *"
  [m, .load main, .convert .truth "_Bool" scan, .convert .nullPtr "Layout *" .null]
private def stream := Expr.arrow "stream" "Reader" m

private def before : List Stmt :=
  let p := Expr.param "program" "RsSpan"
  let bank := Expr.init "DequeBank" [.convert .integral "uint32_t" (.num 0),
    .zero "uint32_t", .zero "uint32_t", .zero "uint32_t", .zero "unsigned int", .zero "unsigned int"]
  let layout := call "deque_layout" "_Bool" "Machine *, Reader *, unsigned int *"
    [m, reader, .unary "&" "unsigned int *" (.dot "bank_bytes" "unsigned int" d)]
  let defs := call "deque_definitions" "_Bool" "Machine *, Reader *, DequeRoutine *"
    [m, reader, .convert .array "DequeRoutine *" (.var "defs" directory.routineType)]
  let rest := call "rs_take" "_Bool" "Reader *, size_t, RsSpan *"
    [reader, .op "-" "size_t" (.load (.dot "len" "size_t" p))
      (.load (.dot "pos" "size_t" (.var "reader" "Reader"))), .unary "&" "RsSpan *" main]
  [.declare [.initialized "reader" "Reader"
      (.init "Reader" [.load p, .convert .integral "size_t" (.num 0)])],
   .declare [.initialized "d" "Deques" (.init "Deques"
      [.init directory.bankType [.filling [.zero "DequeBank", bank]], .zero "_Bool",
       .zero "unsigned int", .zero "unsigned int", .zero "unsigned int", .zero "unsigned int",
       .zero "uint8_t *", .zero "const DequeRoutine *", .zero "uint8_t *"])],
   .declare [⟨"defs", directory.routineType, none, some "MAX_ROUTINES", false⟩],
   .eval (.op "=" "Deques *" (.arrow "deques" "Deques *" m) (.unary "&" "Deques *" d)),
   .declare [.named "main" "RsSpan"],
   .branch (.op "||" "int" (.op "||" "int" (.unary "!" "int" layout) (.unary "!" "int" defs))
     (.unary "!" "int" rest)) (.ret (.convert .truth "_Bool" .no)) .absent,
   .declare [.initialized "status" "Outcome" (walk .yes)],
   .branch (.op "!=" "int" status (code "COMPLETE"))
     (.ret (.convert .truth "_Bool" (.op "==" "int" status (code "SUCCESS_MARKER")))) .absent]

private def after : List Stmt :=
  let complete := Expr.op "==" "int" (.convert .integral "unsigned int" (walk .no)) (code "COMPLETE")
  let done := Expr.op "==" "int" (.load (.dot "pos" "size_t" stream))
    (.load (.dot "len" "size_t" (.dot "bytes" "RsSpan" stream)))
  [.declare [.initialized "ok" "_Bool" (.convert .truth "_Bool" (.op "&&" "int" complete done))],
   .eval (call "free" "void" "void *" [.convert .bit "void *" (.load (.var "owned" "uint8_t *"))]),
   .ret (.load (.var "ok" "_Bool"))]

private def workspaceBody : List Stmt :=
  match runDequeProgram.body with
  | .block xs => (xs.drop before.length).take 11
  | _ => []

theorem wrapper :
    runDequeProgram = ⟨"run_deque_program", "_Bool", "static ",
      [.named "m" "Machine *", .named "program" "RsSpan"], .block (before ++ workspaceBody ++ after)⟩ ∧
    directory.routines = cEnumValue! "MAX_ROUTINES" := ⟨rfl, rfl⟩

private def registers : Expr → Option Nat
  | .enumVal "RS_REGISTERS" => some (cEnumValue! "RS_REGISTERS")
  | _ => none

private def clear : Expr → Option Nat
  | .call "void *" (.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)"))
    [.convert .bit "void *" (.convert .array "uint16_t *"
      (.arrow "length" "uint16_t[1015]" (.load (.arrow "w" "RsWorkspace *"
        (.load (.param "m" "Machine *")))))),
     .num 0 "int", .op "*" "unsigned long" (.convert .integral "unsigned long" n)
       (.sizeOfExpr (.group (.index "uint16_t" (.convert .array "uint16_t *"
         (.arrow "length" "uint16_t[1015]" (.load (.arrow "w" "RsWorkspace *"
           (.load (.param "m" "Machine *")))))) (.num 0 "int"))))] => registers n
  | _ => none

private def width : Expr → Option Nat
  | .sizeOfTy "uint32_t" => some 4
  | .sizeOfTy "uint16_t" => some 2
  | .sizeOfTy "uint8_t" => some 1
  | _ => none

-- The two inputs are the array flag and the reserve comparison. Reading
-- them separately lets the cursor model expose one contiguous buffer.
private def condition : Expr → Option (Bool → Bool → Bool)
  | .convert .integral "int" (.load (.dot "has_arrays" "_Bool" (.var "d" "Deques"))) =>
    some fun arrays _ => arrays
  | .op ">" "int" (.load (.var "size" "size_t")) (.load (.var "reserve" "size_t")) =>
    some fun _ overflow => overflow
  | .op "||" "int" a b => do
    let l ← condition a
    let r ← condition b
    return fun arrays overflow => l arrays overflow || r arrays overflow
  | _ => none

inductive Allocation where | zero | fresh

private def allocation : Expr → Option (Bool → Allocation)
  | .call "void *" (.convert .function "void *(*)(unsigned long, unsigned long)"
    (.fn "calloc" "void *(unsigned long, unsigned long)"))
    [.convert .integral "unsigned long" (.num 1 "int"), .load (.var "size" "size_t")] =>
    some fun _ => .zero
  | .call "void *" (.convert .function "void *(*)(unsigned long)"
    (.fn "malloc" "void *(unsigned long)")) [.load (.var "size" "size_t")] =>
    some fun _ => .fresh
  | .cond "void *" (.convert .integral "int" (.load (.dot "has_arrays" "_Bool" (.var "d" "Deques"))))
      onArray onPlain => do
    let a ← allocation onArray
    let b ← allocation onPlain
    return fun arrays => if arrays then a arrays else b arrays
  | _ => none

structure Layout where
  registers : Nat
  cursorWidth : Nat
  owns : Bool → Bool → Bool
  allocate : Bool → Allocation

private def parse (body : List Stmt) : Option Layout := do
  let [.eval reset, .comment _, .declare [⟨"cursor_bytes", "size_t", some cursor, none, false⟩],
       .declare [⟨"size", "size_t", some size, none, false⟩],
       .declare [⟨"w", "RsWorkspace *", some (.load (.arrow "w" "RsWorkspace *"
         (.load (.param "m" "Machine *")))), none, false⟩],
       .declare [⟨"reserve", "size_t", some reserve, none, false⟩],
       .declare [⟨"owned", "uint8_t *", some (.convert .nullPtr "uint8_t *" .null), none, false⟩],
       .declare [⟨"storage", "uint8_t *", some storage, none, false⟩],
       .branch test (.block [.comment _, .eval assignment, failed, install]) .absent,
       .eval ages, .eval arena] := body | none
  let .op "*" "unsigned long" unit (.convert .integral "unsigned long" (.load
    (.dot "max_cursors" "unsigned int" (.var "d" "Deques")))) := cursor | none
  let .op "+" "size_t" (.load (.var "cursor_bytes" "size_t")) (.convert .integral "size_t"
    (.load (.dot "bank_bytes" "unsigned int" (.var "d" "Deques")))) := size | none
  let .op "*" "size_t" (.cast .integral "size_t" (.group (.op "-" "unsigned int"
      (.load (.arrow "resident_slots" "unsigned int" (.load (.var "w" "RsWorkspace *"))))
      (.convert .integral "unsigned int" skip))))
      (.convert .integral "size_t" (.load (.arrow "cell_width" "unsigned int"
        (.load (.var "w" "RsWorkspace *"))))) := reserve | none
  let .op "+" "uint8_t *" (.convert .array "uint8_t *" (.arrow "payload" "uint8_t[]"
      (.load (.var "w" "RsWorkspace *"))))
      (.op "*" "unsigned int" (.convert .integral "unsigned int" offset)
        (.load (.arrow "cell_width" "unsigned int" (.load (.var "w" "RsWorkspace *"))))) := storage | none
  let .op "=" "uint8_t *" (.var "owned" "uint8_t *") (.convert .bit "uint8_t *" rhs) := assignment | none
  let .branch (.unary "!" "int" (.load (.var "owned" "uint8_t *"))) (.block [
      .eval (.op "=" "RsWorkspaceError" (.arrow "error" "RsWorkspaceError" (.load (.var "w" "RsWorkspace *")))
        (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_ALLOCATION"))),
      .ret (.convert .truth "_Bool" .no)]) .absent := failed | none
  let .eval (.op "=" "uint8_t *" (.var "storage" "uint8_t *")
      (.load (.var "owned" "uint8_t *"))) := install | none
  let .op "=" "uint8_t *" (.dot "ages" "uint8_t *" (.var "d" "Deques"))
      (.load (.var "storage" "uint8_t *")) := ages | none
  let .op "=" "uint8_t *" (.dot "arena" "uint8_t *" (.var "d" "Deques"))
      (.op "+" "uint8_t *" (.load (.var "storage" "uint8_t *"))
        (.load (.var "cursor_bytes" "size_t"))) := arena | none
  let n ← clear reset
  guard ((← registers skip) = n ∧ (← registers offset) = n)
  return ⟨n, ← width unit, ← condition test, ← allocation rhs⟩

def layout := (parse workspaceBody).get (by rfl)

end IR

open IR (layout)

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
  have owns : layout.owns = fun a b => a || b := rfl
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
  have owns : layout.owns = fun a b => a || b := rfl
  have width : layout.cursorWidth = 4 := rfl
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
  have owns : layout.owns true = fun _ => true := rfl
  have zero : layout.allocate true = .zero := rfl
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
