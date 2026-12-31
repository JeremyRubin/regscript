import WalkExecArgReady

/-! Extract the initial register and control state on every successful
  storage path. The allocator contract keeps a fresh block separate
  from live workspace memory. Null returns keep their error path. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}

theorem firstRAM.control :
    SharedDepth v (firstRAM v m workspace count storage p n) (mainReader dir) ⟨0,0⟩ := by
  refine ⟨rfl, ?_, ?_, by decide⟩
  · rw [firstRAM, execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  rw [firstRAM, execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by decide)

structure ReadyMain (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m a : RAM) (site start owner workspace width : Nat) (dir : ReleaseControl.Directory)
    (program : Bytes) (addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32) : Prop where
  walk : AtWalk text domain s v caller pc a site start owner program dir.routines.length addr
    bytes work calls (mainReader dir) []
  table : TableIntact v a m
  registers : CallRegisters v a workspace width (fun _ => [])
  preserve : readLE a 2 (v 2+10056) = 0
  clean : readLE a 2 (v 2+10058) = 0
  shared : SharedDepth v a (mainReader dir) ⟨0,0⟩

theorem ReadyMain.initial
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : dir.cursorBanks.length ≤ 255) (empty : EmptyRegisters v a workspace width)
    (table : TableIntact v a m)
    (walk : AtWalk text domain s v caller pc
      (firstRAM v a workspace dir.cursorBanks.length storage p n) site start owner program
      dir.routines.length addr bytes work calls (mainReader dir) []) :
    ReadyMain text domain s v caller pc m (firstRAM v a workspace dir.cursorBanks.length storage p n)
      site start owner workspace width dir program addr bytes work calls := by
  obtain ⟨regs, preserve, clean⟩ := empty.ready entry space small walk.2.budget.pool
  exact ⟨walk, (TableIntact.initialize space small).trans table, regs, preserve, clean,
    firstRAM.control⟩

def FreshRegisters (v : Registers) (storage size origin n addr len workspace slots width : Nat) :=
  FreshMain v storage size origin n addr len ∧ AwayFromWorkspace workspace slots width storage size

def WithRegisters (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace slots width : Nat) (dir : ReleaseControl.Directory)
    (program : Bytes) (addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshRegisters v p (storageBytes dir) (caller 11) program.length addr bytes.length
      workspace slots width)
    (fun back a owner storage => Link.ThroughFills text domain (fun state =>
      ReadyMain text domain state v caller pc m
        (firstRAM v a workspace dir.cursorBanks.length storage (caller 11+dir.starts.1) dir.main.length)
        site start owner workspace width dir program addr bytes work calls) back)

theorem Launched.registers
    (run : Launched text domain s v caller pc m site start workspace slots width dir program addr bytes
      work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : dir.cursorBanks.length ≤ 255)
    (empty : EmptyRegisters v (clearLengths m workspace) workspace width) :
    WithRegisters text domain s v caller pc m site start workspace slots width dir program addr bytes
      work calls := by
  unfold Launched AfterStorage at run
  unfold WithRegisters AfterStorage
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    exact Link.ThroughFills.map run fun _ walk =>
      ReadyMain.initial entry space small empty (TableIntact.clear space) walk
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents bound clear back t ready ram same value
    have out := resume p contents bound clear back t ready ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i live
    rw [if_neg live] at out
    intro fresh
    exact Link.ThroughFills.map (out fresh.1) fun _ walk =>
      ReadyMain.initial entry space small (empty.allocate space fresh.1.program.1 fresh.2)
        ((TableIntact.allocate fresh.1.program.1).trans (TableIntact.clear space)) walk

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
