import WalkArenaFailure
import Link.Host

/-! Model the external allocator at its actual link. A null return
  preserves RAM. A successful malloc supplies arbitrary bytes and a
  successful calloc supplies zero bytes over exactly the requested
  interval. It must leave the live page tracker slot outside the new
  allocation. The driver reads that slot before its first step. -/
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

variable {zero : Bool} {p machine : Nat} {post : Nat → RAM → Cpu → Prop}

def allocationRAM (m : RAM) (zero : Bool) (p size : Nat) (contents : RAM) : RAM :=
  if p = 0 then m else fun k =>
    if p ≤ k ∧ k < p+size then (if zero then 0 else contents (k-p)) else m k

def AwayFromTracker (m : RAM) (machine p size : Nat) :=
  p = 0 ∨ p+size ≤ trackerSlot m machine ∨ trackerSlot m machine+8 ≤ p

def ThroughAllocation (text : List Nat) (domain : Nat → Prop) (s : Cpu) (m : RAM)
    (machine site size : Nat) (zero : Bool) (post : Nat → RAM → Cpu → Prop) :=
  ∃ fuel w, Link.AtPC text domain s fuel (allocPC zero) w m ∧ ArenaRequest w site size zero ∧
    ∀ p contents, p < 2^64 → AwayFromTracker m machine p size → ∀ back t,
      Ready back t (ptr (allocLink site zero)) →
      Covers back (allocationRAM m zero p size contents) domain →
      Restores w t → t 10 = p →
      post p (allocationRAM m zero p size contents) back

theorem ThroughAllocation.realize
    (run : ThroughAllocation text domain s m machine site size zero post)
    (fits : p < 2^64) (contents : RAM) (away : AwayFromTracker m machine p size) :
    ∃ back, post p (allocationRAM m zero p size contents) back := by
  obtain ⟨_, _, hit, call, resume⟩ := run
  obtain ⟨_, _, ready, data, saved, value⟩ :=
    hit.hostReturn (allocationRAM m zero p size contents) fits
  rw [call.link] at ready
  exact ⟨_, resume p contents fits away _ _ ready data saved value⟩

theorem ThroughAllocation.failure
    (run : ThroughAllocation text domain s m machine site size zero post) : ∃ back, post 0 m back :=
  run.realize (p := 0) (by decide) m (.inl rfl)

theorem allocationRAM.outside {k : Nat} {contents : RAM} (other : k < p ∨ p+size ≤ k) :
    allocationRAM m zero p size contents k = m k := by
  unfold allocationRAM
  by_cases null : p = 0
  · rw [if_pos null]
  rw [if_neg null, if_neg (by omega)]

theorem allocationRAM.zeroed {k : Nat} {contents : RAM} (live : p ≠ 0) (lo : p ≤ k) (hi : k < p+size) :
    allocationRAM m true p size contents k = 0 := by
  simp [allocationRAM, live, lo, hi]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
