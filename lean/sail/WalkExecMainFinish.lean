import WalkExecLaunch
import WalkExecEmptyPaths
import WalkExecArgInputs

/-! Reduce a complete deque result to execution of the scanned main
  range. Both storage paths start with an empty control stack,
  the original outer ordinal and the original stream counters.
  A failed allocation retains its own failure exit. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner workspace slots width storage : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory} {work : Work} {calls : UInt32}
  {cost length pos : Nat} {ok : Bool}

def MainExecution (text : List Nat) (domain : Nat → Prop) (v caller : Registers)
    (pc site start : Nat) (program : List UInt8) (dir : ReleaseControl.Directory)
    (addr : Nat) (bytes : List Nat) (work : Work) (length pos ordinal : Nat) (ok : Bool) :=
  ∀ {s m owner calls}, AtWalk text domain s v caller pc m site start owner program
    dir.routines.length addr bytes work calls (mainReader dir) [] →
    StreamCounters v m length pos → SharedDepth v m (mainReader dir) ⟨0,0⟩ →
    readLE m 1 (v 10+64) = ordinal → ∃ a, ThroughFree text domain s v caller pc a site owner ok

theorem toFirst.finish {ordinal : Nat}
    (first : toFirst text domain s v caller pc m site start workspace owner storage dir)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (data : MainData domain v m (caller 11) program dir addr bytes work calls)
    (stream : StreamCounters v m length pos)
    (outer : readLE m 1 (v 10+64) = ordinal)
    (execute : MainExecution text domain v caller pc site start program dir addr bytes work
      length pos ordinal ok) :
    Finishing text domain s v caller pc site owner ok := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  apply Link.ThroughFills.map first
  intro back hit
  refine execute ⟨hit, data.initial entry space apart parsed⟩
    (stream.keep fun k lo hi => firstRAM.machine entry space small (by omega) (by omega))
    firstRAM.control ?_
  exact (read_same _ _ (fun k lo hi =>
    firstRAM.machine entry space small (by omega) (by omega))).trans outer

theorem MainEntry.finish
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (v 10+72) = caller 11) (stream : StreamCounters v m length pos)
    (execute : MainExecution text domain v caller pc site start program dir addr bytes
      (bodyCost work cost) length pos (readLE m 1 (v 10+64)) ok) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length addr bytes.length) ok := by
  unfold MainEntry at run
  rw [decision] at run
  obtain ⟨a, writes, data, _, paths⟩ := run
  obtain ⟨_, _, _, valid, enough, _⟩ := preflightDecision.complete decision
  rw [parsed] at valid
  cases valid
  let c := readLE m 4 (v 10+24)
  have initial : c = c.toUInt32.toNat := (UInt32.toNat_ofNat_of_lt' (read_fits m 4 _)).symm
  have prepared := data.prepareMain writes input space apart parsed enough initial
  have driver := data.driver writes input space apart.wire parsed base
  have main : MainData domain v (clearLengths a workspace) (caller 11) program dir addr bytes
      (bodyCost work cost) c.toUInt32 :=
    ⟨driver, data.execFields space, prepared.budget, prepared.rom, input.wireSafe⟩
  have kept := stream.scanned input.toDequeCaller writes space
  have outer : readLE (clearLengths a workspace) 1 (v 10+64) = readLE m 1 (v 10+64) := by
    have := input.top
    have := input.high
    have := input.machine
    apply read_same
    intro k lo hi
    rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega), arenaReference,
      preflightRAM.keep (by omega), input.keepMachine (by omega) (by omega)]
  refine ⟨a, writes, ?_⟩
  apply paths.finish (fun _ h => h.program.1)
  · intro first
    exact first.finish input.toDequeCaller space apart parsed main kept outer execute
  intro zero p contents back fresh first
  have := fresh.program.1.2
  refine first.finish input.toDequeCaller space apart parsed (main.allocate fresh)
    (kept.keep fun k lo hi => allocationRAM.outside (by omega)) ?_ execute
  exact (read_same _ _ (fun k lo hi => allocationRAM.outside (by omega))).trans outer

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
