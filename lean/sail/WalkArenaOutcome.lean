import WalkArenaSelect
import WalkDequeDecision

/-! Compose the scan, named-register reset and storage choice from
  the original function entry. Keep the last scanned RAM as the
  reference for the exact length clear and later arena writes. -/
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

variable {plan : Backing}

theorem DequeFrame.keepSpills (frame : DequeFrame domain v w caller pc m)
    (same : ∀ k, v 2+20544 ≤ k → k < v 2+22576 → a k = m k) :
    DequeFrame domain v w caller pc a := by
  refine ⟨frame.sp, frame.top, frame.room, frame.link, frame.fixed, ?_⟩
  intro x mem
  obtain ⟨mapped, stored⟩ := frame.saved x mem
  have := dequeSlots.inside x mem
  exact ⟨mapped, (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored⟩

theorem Selected.args (selected : Selected text domain s t m site workspace width size plan)
    (args : TableArgs domain v w) (same : Steady w t) : TableArgs domain v t := by
  cases plan <;> obtain ⟨_, hit, _⟩ := selected <;> exact args.after same hit

def arenaReference (v caller : Registers) (m : RAM) (program : List UInt8) (work : Work) :=
  preflightRAM v (dequeInstalled v caller m) program work

structure AtArena (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v t caller : Registers)
    (pc : Nat) (a : RAM) (site : Nat) (program : List UInt8) (addr : Nat) (bytes : List Nat)
    (workspace slots width : Nat) (dir : ReleaseControl.Directory) : Prop where
  args : TableArgs domain v t
  frame : DequeFrame domain v t caller pc (clearLengths a workspace)
  data : RuntimeDirectory domain v a program (caller 11) addr bytes dir
  records : ∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (.ready defs) →
    Recorded v 0 a defs
  regs : ArenaRegs t workspace dir.cursorBanks.length
  selected : Selected text domain s t (clearLengths a workspace) site workspace width
    (storageBytes dir) (backing dir slots width)

def ArenaOutcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site : Nat) (program : List UInt8) (addr : Nat) (bytes : List Nat)
    (workspace slots width : Nat) (work : Work) :=
  let ref := arenaReference v caller m program work
  match preflightDecision program work with
  | .inl ok => Outcome text domain s v caller pc ref site program (caller 11) addr bytes (.inl ok)
  | .inr dir => ∃ t a, LocalWrites v a ref ∧
      AtArena text domain s v t caller pc a site program addr bytes workspace slots width dir

theorem ArenaStart.choose (start : ArenaStart (loadLinked text 0) site)
    (choice : ArenaChoice (loadLinked text 0) site) (image : Link.Image text)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (data : ArenaHeader m workspace slots width)
    (scan : Outcome text domain s v caller pc (arenaReference v caller m program work) site
      program (caller 11) addr bytes (preflightDecision program work)) :
    Link.ThroughFills text domain (fun back =>
      ArenaOutcome text domain back v caller pc m site program addr bytes workspace slots width work) s := by
  unfold ArenaOutcome
  cases decision : preflightDecision program work with
  | inl ok =>
    rw [decision] at scan
    exact .done scan
  | inr d =>
    rw [decision] at scan
    obtain ⟨_, _, _, writes, hit, args, frame, _, runtime, records⟩ := scan
    obtain ⟨_, _, _, parsed, _⟩ := preflightDecision.complete decision
    have pointer := input.afterScan writes
    apply start.reset image args input.toDequeCaller space hit pointer
    intro back r ready ram saved
    obtain ⟨_, step, keep, regs, size⟩ :=
      start.read image args input.toDequeCaller space runtime pointer ready ram saved
    obtain ⟨_, same, current, selected⟩ := choice.select image space (space.afterScan data writes)
      step regs size (storageBytes.positive parsed) (storageBytes.limit runtime)
    have held := keep.trans same
    have spills := (frame.steady held).keepSpills
      (fun k lo hi => clearLengths.stack (m := _) space k (by omega) hi)
    exact .done ⟨_, _, writes, selected.args args held, spills, runtime, records, current, selected⟩

theorem DequeStart.arena (start : DequeStart (loadLinked text 0) site)
    (code : LayoutCode text site addr bytes) (reset : ArenaStart (loadLinked text 0) site)
    (choice : ArenaChoice (loadLinked text 0) site)
    (entry : Ready s caller (ptr (site-365))) (ram : Covers s m domain)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (data : ArenaHeader m workspace slots width) :
    Link.ThroughFills text domain (fun back =>
      ArenaOutcome text domain back v caller pc m site program addr bytes workspace slots width work) s := by
  have run := start.preflight code entry ram input
  unfold LayoutResult at run
  clear entry ram
  induction run with
  | done h => exact reset.choose choice code.header.image input space data h
  | call hit valid _ ih => exact .call hit valid ih

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
