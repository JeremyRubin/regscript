import WalkExecPushInitial
import WalkExecCursorRows
import WalkExecBankBacking
import WalkExecMainFinish
import WalkExecControlCode
import WalkExecResultWords

/-! Supply both source views to the main execution proof on
  every successful backing path. Preserve the null allocator result. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter
variable {p n count site start addr owner : Nat} {s : Cpu}
  {text bytes : List Nat} {contents : RAM} {zero : Bool} {calls : UInt32}
  {work : CSource.Charge.Work}
variable {initial : RAM} {budget : CSource.Charge.Work} {answer : Option ReleaseMachine.State}
  {length pos : Nat}

/-- The current rows and table pointer still match the directory and
    the peak depths recorded by the completed scan. -/
def RoutineTable (domain : Nat → Prop) (v : Registers) (a : RAM) (program : List UInt8)
    (origin addr : Nat) (bytes : List Nat) (dir : ReleaseControl.Directory)
    (defs : List ReleaseControl.Routine) :=
  ∃ mem, RuntimeDirectory domain v mem program origin addr bytes dir ∧
    Recorded v 0 mem defs ∧ TableIntact v a mem

/-- The service table pointer, stream pointer and program span remain
    fixed while the interpreter updates counters and the active curve. -/
def InputFields (v : Registers) (a m : RAM) :=
  ∀ k, (v 10+8 ≤ k ∧ k < v 10+16 ∨ v 10+40 ≤ k ∧ k < v 10+48 ∨
    v 10+72 ≤ k ∧ k < v 10+88) → a k = m k

/-- The cache and curve start with the input setup values. Both may
    change once the walk starts. -/
structure StartupFields (v : Registers) (a m : RAM) : Prop where
  fixed : InputFields v a m
  records : ∀ k, v 10+88 ≤ k → k < v 10+344 → a k = m k

-- Zero denotes resident storage, whose separation is checked by
-- the workspace proof. An empty stream has no bytes to protect.
def StreamApart (p len owner size : Nat) :=
  owner ≠ 0 → len ≠ 0 → p+len ≤ owner ∨ owner+size ≤ p

/-- Extra separation requirements concern allocated banks only.
    A resident bank already lies inside the supplied workspace. -/
def SourceExecution (svc : Option Link.Services) (extra : Nat → Prop)
    (text : List Nat) (domain : Nat → Prop) (v caller : Registers)
    (pc site start : Nat) (program : List UInt8) (dir : ReleaseControl.Directory) (addr : Nat)
    (bytes : List Nat) (work : CSource.Charge.Work) (calls : UInt32)
    (workspace slots width length pos : Nat) (initial : RAM) (budget : CSource.Charge.Work)
    (answer : Option ReleaseMachine.State) :=
  ∀ {s a owner lengths storage},
    AtRange text domain s v caller pc site start owner program dir.routines.length addr bytes
      (mainReader dir) [] [] [] a work calls →
    CallRegisters v a workspace width (fun _ => []) →
    readLE a 2 (v 2+10056) = 0 →
    MoveBanks domain v a workspace width lengths storage (initialBanks dir.banks) →
    StreamCounters v a length pos → readLE a 1 (v 10+65) = 0 →
    (∀ k, v 10+28 ≤ k → k < v 10+36 → a k = initial k) →
    CallerBytes v workspace width owner (storageBytes dir) initial a →
    StartupFields v a initial →
    (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs) →
      RoutineTable domain v a program (caller 11) addr bytes dir defs) →
    PushRows domain v a workspace lengths storage dir (initialBanks dir.banks) →
    CursorRows v a workspace dir.cursorBanks (List.replicate dir.cursorBanks.length 0) →
    BankPlan domain v dir (caller 11) program.length addr bytes.length workspace slots width
      owner storage →
    StreamApart (readLE initial 8 (v 10+40)) length owner (storageBytes dir) →
    (owner ≠ 0 → extra owner) →
    Link.ThroughCalls text domain svc (fun state =>
      ResultAtFree text domain state v caller pc site owner workspace width (storageBytes dir)
        initial budget answer) s

variable {svc : Option Link.Services} {extra : Nat → Prop}

theorem ReadyMain.sources
    (ready : ReadyMain text domain s v caller pc m a site start owner workspace width
      dir program addr bytes work calls)
    (data : RuntimeDirectory domain v m program (caller 11) addr bytes dir)
    (recorded : ∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs) →
      Recorded v 0 m defs)
    (banks : MoveBanks domain v a workspace width lengths storage (initialBanks dir.banks))
    (rows : PushRows domain v a workspace lengths storage dir (initialBanks dir.banks))
    (cursors : CursorRows v a workspace dir.cursorBanks (List.replicate dir.cursorBanks.length 0))
    (plan : BankPlan domain v dir (caller 11) program.length addr bytes.length workspace slots width
      owner storage)
    (apart : StreamApart (readLE initial 8 (v 10+40)) length owner (storageBytes dir))
    (protectedBytes : owner ≠ 0 → extra owner)
    (stream : StreamCounters v (clearLengths m workspace) length pos)
    (outer : readLE (clearLengths m workspace) 1 (v 10+64) = 0)
    (inactive : readLE (clearLengths m workspace) 1 (v 10+65) = 0)
    (kept : CallerBytes v workspace width owner (storageBytes dir) initial a)
    (same : ∀ k, v 10 ≤ k → k < v 10+352 → a k = clearLengths m workspace k)
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → clearLengths m workspace k = initial k)
    (input : StartupFields v (clearLengths m workspace) initial)
    (execute : SourceExecution svc extra text domain v caller pc site start program dir addr bytes work calls
      workspace slots width length pos initial budget answer) :
    Link.ThroughCalls text domain svc (fun state =>
      ResultAtFree text domain state v caller pc site owner workspace width (storageBytes dir)
        initial budget answer) s := by
  have agree (n : Nat) (small : n < 352) :
      readLE a 1 (v 10+n) = readLE (clearLengths m workspace) 1 (v 10+n) :=
    read_same _ _ (fun k lo hi => same k (by omega) (by omega))
  have live : LiveFrames v a (mainReader dir) [] [] :=
    ⟨rfl, ⟨ready.walk.2.driver.depth, ready.shared.loops, trivial, trivial,
      (agree 64 (by decide)).trans outer⟩, ready.shared.definition, rfl, by decide, by decide,
      fun ne => (ne rfl).elim⟩
  exact execute ⟨ready.walk, live⟩ ready.registers ready.preserve banks
    (stream.keep fun k lo hi => same k (by omega) (by omega)) ((agree 65 (by decide)).trans inactive)
    (fun k lo hi => (same k (by omega) (by omega)).trans (hash k lo hi)) kept
    ⟨fun k field => (same k (by omega) (by omega)).trans (input.fixed k field),
      fun k lo hi => (same k (by omega) (by omega)).trans (input.records k lo hi)⟩
    (fun defs decoded => ⟨m, data, recorded defs decoded, ready.table⟩) rows cursors plan apart protectedBytes

theorem WithRegisters.finishSources
    (run : WithRegisters text domain s v caller pc m site start workspace slots width dir
      program addr bytes work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (data : RuntimeDirectory domain v m program (caller 11) addr bytes dir)
    (recorded : ∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs) →
      Recorded v 0 m defs)
    (preserved : ∀ k, CallerByte v workspace width k → clearLengths m workspace k = initial k)
    (stream : StreamCounters v (clearLengths m workspace) length pos)
    (outer : readLE (clearLengths m workspace) 1 (v 10+64) = 0)
    (inactive : readLE (clearLengths m workspace) 1 (v 10+65) = 0)
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → clearLengths m workspace k = initial k)
    (input : StartupFields v (clearLengths m workspace) initial)
    (execute : SourceExecution svc extra text domain v caller pc site start program dir addr bytes work calls
      workspace slots width length pos initial budget answer) :
    ResultPaths svc text domain s v caller pc m site workspace slots width dir
      (fun p => FreshSources domain v p dir (caller 11) program.length addr bytes.length
        workspace slots width ∧ StreamApart (readLE initial 8 (v 10+40)) length p
          (storageBytes dir) ∧ (p ≠ 0 → extra p)) initial budget answer := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  unfold WithRegisters AfterStorage at run
  unfold ResultPaths AfterStorage
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    apply Link.ThroughFills.map run
    intro state ready
    exact ready.sources data recorded
      (firstRAM.residentMoveBanks data.storage entry space parsed small plan ready.walk.2.budget.pool)
      (firstRAM.residentPushRows data.storage entry space parsed small plan ready.registers.fields.pointer)
      (firstRAM.residentCursorRows data space parsed small plan)
      (.resident (backing.fits plan)) (by intro h; contradiction) (by intro h; contradiction)
      stream outer inactive
      (fun k live _ => (live.ready small).trans (preserved k live))
      (fun _ lo hi => firstRAM.machine entry space small lo hi) hash input execute
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound clear back t state ram same value
    have out := resume p contents bound clear back t state ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    rintro ⟨fresh, apart, protectedBytes⟩
    have := fresh.fresh.1.program.1.2
    apply Link.ThroughFills.map (out fresh.fresh)
    intro cpu ready
    refine ready.sources data recorded
      (firstRAM.allocatedMoveBanks data.storage entry space parsed small plan live fresh ready.walk.2.budget.pool)
      (firstRAM.allocatedPushRows data.storage entry space parsed small fresh ready.registers.fields.pointer)
      (firstRAM.allocatedCursorRows data space small fresh)
      (.allocated live fresh) apart protectedBytes stream outer inactive ?_ ?_ hash input execute
    · intro k byte outside
      exact (byte.ready small).trans
        ((allocationRAM.outside (by simpa [bankBase, live] using outside)).trans (preserved k byte))
    intro k lo hi
    exact (firstRAM.machine entry space small lo hi).trans (allocationRAM.outside (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
