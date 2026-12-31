import WalkExecInvoke

/-! Join cursor initialization to the first execution-mode call.
  The memory at the call is determined by the incoming RAM, workspace
  and the actual storage address on either successful path. -/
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

def firstRAM (v : Registers) (m : RAM) (workspace count storage p n : Nat) :=
  execRAM v (storageRAM v m workspace count storage) p n

def FirstExec (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) :=
  ∃ fuel t, Link.AtPC text domain s fuel start t m ∧ TableArgs domain v t ∧
    DequeFrame domain v t caller pc m ∧ ExecCall v t site owner

theorem ResidentPages.initialized (pages : ResidentPages domain v workspace m)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255) :
    ResidentMode domain v (storageRAM v m workspace count storage) := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.headerSize
  have := space.safe.2
  have := pages.safe.1
  have := pages.clear
  refine ⟨readLE m 8 (v 10+8), fun k lo hi => entry.mapped k (by omega) (by omega),
    read_same _ _ ?_, pages.room, pages.mapped, ?_⟩
  · intro k lo hi
    exact storageRAM.keep (by omega) (by omega) (by omega)
  change readLE _ 8 (trackerSlot m (v 10)) = _
  exact (read_same _ _ (fun k lo hi => storageRAM.keep (by omega) (by omega) (by omega))).trans
    pages.disabled

theorem AtStorage.first
    (live : AtStorage text domain s v caller pc m m site workspace count owner storage)
    (cursor : CursorCode (loadLinked text 0) site) (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255)
    (fields : ExecFields domain v m p n) (pages : ResidentPages domain v workspace m) :
    Link.ThroughFills text domain (fun back => FirstExec text domain back v caller pc
      (firstRAM v m workspace count storage p n) site start owner) s := by
  apply live.initialize cursor image space small
  intro back steps t hit args frame owned
  exact .done ⟨_, code.first image args frame owned hit (fields.initialized entry space small)
    (pages.initialized entry space small)⟩

theorem firstRAM.machine {k : Nat} (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255)
    (lo : v 10 ≤ k) (hi : k < v 10+352) :
    firstRAM v m workspace count storage p n k = m k := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.headerSize
  have := space.safe.2
  rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega) (by omega)]

theorem firstRAM.pointers (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255) (fits : storage < 2^64) :
    CursorState v (firstRAM v m workspace count storage p n) workspace count storage := by
  have first := storageRAM.pointers (m := m) space small fits
  have := space.headerSize
  have := space.safe.1
  unfold firstRAM
  refine ⟨(read_same _ _ ?_).trans first.ages, (read_same _ _ ?_).trans first.arena, ?_⟩
  · intro k lo hi; exact execRAM.keep (by omega) (by omega)
  · intro k lo hi; exact execRAM.keep (by omega) (by omega)
  intro i inside
  exact (read_same _ _ (fun k lo hi => execRAM.keep (by omega) (by omega))).trans (first.zero i inside)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
