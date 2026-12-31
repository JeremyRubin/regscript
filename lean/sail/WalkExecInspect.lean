import WalkExecDepth

/-! Characterize precisely when run_deque_main can pop a call. In
  every other case immediately reenter rs_walk_step with the same RAM. -/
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

variable {fs : List Suspended} {f : Suspended}

def AtPop (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner n : Nat) :=
  ∃ w, Driver text domain s v w caller pc m owner (site+230) ∧ PopRegs v w n

def returnReady (v : Registers) (m : RAM) (f : Suspended) :=
  readLE m 8 (v 2+10104) = readLE m 8 (v 2+10096) ∧ readLE m 4 (v 2+10548) = f.depth

instance (v : Registers) (m : RAM) (f : Suspended) : Decidable (returnReady v m f) := by
  unfold returnReady
  infer_instance

theorem AtLoop.inspect (loop : AtLoop text domain s v caller pc m site owner)
    (code : ExecEntry (loadLinked text 0) site start)
    (check : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (stack : ReturnStack v m (f::fs)) :
    if returnReady v m f then AtPop text domain s v caller pc m site owner fs.length
    else FirstExec text domain s v caller pc m site start owner := by
  obtain ⟨_, active, num⟩ := AtLoop.active (site := site) loop code image entry stack
  obtain ⟨_, range, keep⟩ := Driver.range (site := site) active check image entry
  by_cases more : readLE m 8 (v 2+10104) ≠ readLE m 8 (v 2+10096)
  · rw [if_pos more] at range
    rw [if_neg (fun ready : returnReady v m f => more ready.1)]
    exact Driver.invoke (site := site) range code image
  rw [if_neg more] at range
  obtain ⟨_, depth, regs⟩ := Driver.testDepth (site := site) range check image entry stack (keep.trans num)
  by_cases deeper : readLE m 4 (v 2+10548) ≠ f.depth
  · rw [if_pos deeper] at depth
    rw [if_neg (fun ready : returnReady v m f => deeper ready.2)]
    exact Driver.invoke (site := site) depth code image
  rw [if_neg deeper] at depth
  rw [if_pos (show returnReady v m f from ⟨Decidable.of_not_not more, Decidable.of_not_not deeper⟩)]
  exact ⟨_, depth, regs⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
