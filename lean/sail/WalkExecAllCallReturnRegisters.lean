import WalkExecAllArgRestore
import WalkExecAllCallReturn

/-! The last stack pop clears the adjacent masks with a single word
    store. Nested pops leave both masks and the shared shadow intact.
    In either case the return path leaves the workspace unchanged. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier

variable {e : Main} {m a : RAM} {p len returns : Nat}
  {original result : Register → Bytes} {f : Suspended}

private theorem zeroPair (m : RAM) (p : Nat) (word : readLE m 4 p = 0) :
    readLE m 2 p = 0 ∧ readLE m 2 (p+2) = 0 := by
  change readLE m 2 p = 0 ∧ readLE m 2 (p+1+1) = 0
  simp only [readLE] at word ⊢
  omega

theorem CalleeReturn.outerMasks {v : Registers} {origin : Nat} :
    readLE (returnRAM v a 0 origin f) 2 (v 2+10056) = 0 ∧
    readLE (returnRAM v a 0 origin f) 2 (v 2+10058) = 0 :=
  zeroPair _ _ returnRAM.masks

theorem ArgSaved.restoreReturn (saved : ArgSaved e a m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (mask : readLE m 2 (e.v 2+10056) = 32767 ^^^ returns)
    (input : CallRegisters e.v m e.workspace e.width original)
    (clean : ∀ r : Register, dirtyBit e.v m r.val = false)
    (current : CallRegisters e.v a e.workspace e.width result) :
    CallRegisters e.v (returnRAM e.v a 0 (e.caller 11) f) e.workspace e.width
      (fun r => if returns.testBit r.val then result r else original r) := by
  have same : CallWrites e.v (returnRAM e.v a 0 (e.caller 11) f) a := .driver .pop
  exact ⟨same.regFields entry space current.fields,
    saved.restore mask input.view clean current.view CalleeReturn.outerMasks.2
      (fun i lo hi => same.workspaceBytes space i (by omega) (by omega))⟩

theorem ArgSaved.clobberReturn (saved : ArgSaved e a m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (mask : readLE m 2 (e.v 2+10056) = 0)
    (current : CallRegisters e.v a e.workspace e.width result) :
    CallRegisters e.v (returnRAM e.v a 0 (e.caller 11) f) e.workspace e.width result := by
  have same : CallWrites e.v (returnRAM e.v a 0 (e.caller 11) f) a := .driver .pop
  exact ⟨same.regFields entry space current.fields,
    saved.clobber mask current.view CalleeReturn.outerMasks.2
      (fun i lo hi => same.workspaceBytes space i (by omega) (by omega))⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
