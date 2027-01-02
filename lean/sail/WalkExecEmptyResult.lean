import WalkExecFree

/-! From the main entry boundary, an empty main range reaches
  free after one rs_walk_step. Compare the original stream counters
  even though the intermediate calls and scratch writes changed RAM. -/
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

variable {length pos : Nat}

structure ExecFinish (text : List Nat) (site start : Nat) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+170) 112 WalkBatch.slots
  exhausted : EndCode (loadLinked text 0) start
  status : ExecExit (loadLinked text 0) site
  exit : DequeExit (loadLinked text 0) site

theorem StreamCounters.scanned (stream : StreamCounters v m length pos)
    (entry : DequeCaller domain v caller pc)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (space : ArenaSpace domain v workspace slots width) :
    StreamCounters v (clearLengths a workspace) length pos := by
  have := entry.top
  have := entry.high
  have := entry.machine
  apply stream.keep
  intro k lo hi
  rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega), arenaReference,
    preflightRAM.keep (by omega), entry.keepMachine (by omega) (by omega)]

def Finishing (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v caller : Registers) (pc site owner : Nat) (ok : Bool) :=
  Link.ThroughFills text domain (fun back =>
    ∃ a, ThroughFree text domain back v caller pc a site owner ok) s

theorem toFirst.empty
    (run : toFirst text domain s v caller pc m site start workspace owner storage dir)
    (code : ExecFinish text site start) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width) (small : dir.cursorBanks.length ≤ 255)
    (empty : dir.main = []) (stream : StreamCounters v m length pos)
    (fits : caller 11+dir.starts.1 < 2^64)
    (away : caller 11+dir.starts.1 ≤ v 2-4016 ∨ v 2+22576 ≤ caller 11+dir.starts.1) :
    Finishing text domain s v caller pc site owner (decide (pos = length)) := by
  unfold toFirst firstRAM at run
  rw [empty, List.length_nil] at run
  apply run.map
  intro back first
  obtain ⟨a, writes, status⟩ :=
    first.empty code.exhausted code.image code.push code.pop entry fits away
  have := entry.top
  have := entry.high
  have := entry.machine
  have kept : StreamCounters v a length pos := by
    apply stream.keep
    intro k lo hi
    rw [writes k (by omega)]
    exact firstRAM.machine entry space small (by omega) (by omega)
  exact ⟨_, (status.complete code.status code.image entry kept).free code.status code.exit code.image⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
