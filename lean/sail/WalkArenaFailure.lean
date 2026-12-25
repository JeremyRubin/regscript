import WalkArenaReturn

/-! Allocation failure sets RS_WORKSPACE_ALLOCATION and returns
  false through the same thirteen-register epilogue as early exits. -/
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

variable {zero : Bool}

def allocationError (m : RAM) (workspace : Nat) := storeLE m 4 (workspace+4048) 1

theorem allocationError.read : readLE (allocationError m workspace) 4 (workspace+4048) = 1 :=
  read_store _ _ _ _ (by decide)

private theorem failedRegs (op : Alu) (w : Registers) :
    let t := put (put w 10 (op.plus 0 0)) 11 (op.plus 0 1)
    Steady w t ∧ t 10 = op.plus 0 0 := by
  refine ⟨?_, rfl⟩
  intro k _ quiet _ _ _ _ _
  have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [put, free, ↓reduceIte]

theorem ArenaChoice.fail (code : ArenaChoice (loadLinked text 0) site)
    (exit : DequeExit (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+167) w m)
    (regs : ArenaRegs w workspace count) (frame : DequeFrame domain v w caller pc m) :
    ∃ t, Preserved caller t ∧ t 10 = 0 ∧
      Link.AtPC text domain s (fuel+4+3+15) pc t (allocationError m workspace) := by
  have := space.fits
  have := space.headerSize
  have := space.safe.1
  let r := put (put w 10 (rv.plus 0 0)) 11 (rv.plus 0 1)
  have step : Link.AtPC text domain s (fuel+4) (site+136) r (allocationError m workspace) := by
    apply hit.then_segment image (by decide)
    rw [code.error, regs.offset,
      show rv.plus (workspace+2047) 2001 = workspace+4048 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  obtain ⟨same, value⟩ := failedRegs rv w
  have changed : DequeFrame domain v r caller pc (allocationError m workspace) :=
    (frame.steady same).keepSpills (fun k lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨_, abi, result, done⟩ := exit.finish image step changed
  exact ⟨_, abi, result.trans value, done⟩

theorem ArenaChoice.null (code : ArenaChoice (loadLinked text 0) site)
    (exit : DequeExit (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (regs : ArenaRegs w workspace count) (frame : DequeFrame domain v w caller pc m)
    (ready : Ready s t (ptr (allocLink site zero))) (ram : Covers s m domain)
    (saved : Restores w t) (null : t 10 = 0) :
    ∃ fuel u, Preserved caller u ∧ u 10 = 0 ∧
      Link.AtPC text domain s fuel pc u (allocationError m workspace) := by
  obtain ⟨_, _, hit, same, live, _, _⟩ := code.returned image ready ram regs saved null (by decide)
  rw [if_neg (by simp)] at hit
  exact ⟨_, code.fail exit image space hit live (frame.steady same)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
