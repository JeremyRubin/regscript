import WalkExecInitial

/-! Launch the execution proof from the verified scan and workspace
  setup, for either resident or allocated storage. Only a nonnull
  allocator result needs the disjointness conditions. -/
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

variable {cost : Nat} {calls : UInt32}

def AtWalk (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (program : List UInt8) (count addr : Nat)
    (bytes : List Nat) (work : Work) (calls : UInt32) (cur : Suspended) (fs : List Suspended) :=
  FirstExec text domain s v caller pc m site start owner ∧
    ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs

def Launched (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace slots width : Nat) (dir : ReleaseControl.Directory)
    (program : List UInt8) (addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length addr bytes.length)
    (fun back a owner storage => Link.ThroughFills text domain (fun state =>
      AtWalk text domain state v caller pc
        (firstRAM v a workspace dir.cursorBanks.length storage (caller 11+dir.starts.1) dir.main.length)
        site start owner program dir.routines.length addr bytes work calls (mainReader dir) []) back)

theorem StoragePaths.launch
    (paths : StoragePaths text domain s v caller pc m site start workspace slots width dir)
    (data : MainData domain v (clearLengths m workspace) (caller 11) program dir addr bytes work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    Launched text domain s v caller pc m site start workspace slots width dir program addr bytes
      work calls := by
  unfold StoragePaths at paths
  unfold Launched AfterStorage
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at paths
    exact Link.ThroughFills.map paths (fun _ first => ⟨first, data.initial entry space apart parsed⟩)
  | allocate zero =>
    rw [plan] at paths
    obtain ⟨_, _, hit, call, resume⟩ := paths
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
    apply Link.ThroughFills.map (out fresh.program.1)
    exact fun _ first => ⟨first, (data.allocate fresh).initial entry space apart parsed⟩

theorem MainEntry.launch
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (v 10+24) = calls.toNat) (base : readLE m 8 (v 10+72) = caller 11) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      RuntimeDirectory domain v a program (caller 11) addr bytes dir ∧
      (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir =
        some (ReleaseControl.Definitions.ready defs) → Recorded v 0 a defs) ∧
      Launched text domain s v caller pc a site start workspace slots width dir program addr bytes
        (bodyCost work cost) calls := by
  unfold MainEntry at run
  rw [decision] at run
  obtain ⟨a, writes, data, records, paths⟩ := run
  obtain ⟨_, _, _, valid, enough, _⟩ := preflightDecision.complete decision
  rw [parsed] at valid
  cases valid
  have prepared := data.prepareMain writes input space apart parsed enough initial
  have driver := data.driver writes input space apart.wire parsed base
  exact ⟨a, writes, data, records, paths.launch
    ⟨driver, data.execFields space, prepared.budget, prepared.rom, input.wireSafe⟩
    input.toDequeCaller space apart parsed⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
