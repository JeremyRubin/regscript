import WalkExecAllPushRun

/-! The MOVE destination nibble 15 is a push to bank zero. The
  default pool also contains a bank. Obtain its row from the same
  invariant as declared banks, with no selector-specific cases. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier

variable {e : Main} {lengths storage slots : Nat}
  {policy push take reader operand source writer cell : Nat}
  {l : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem PushBody.run
    (address : e.addr = 0x1b078) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace) :
    PushBody e lengths storage effects defs policy push := by
  intro k pos sel rest st s a z work calls cursor w xs t u m ptr paid _ enough pointer read hit state
  have stack := pushStack (e := e) space hit
  have := hit.stack
  have := space.room
  have inner := hit.inner.sp
  unfold PolicyOp.base at inner
  have resume : WriteReturn e u m (policy+842) := by
    intro back r ok result outer kept
    have effect := code.effect
    rw [address] at effect
    exact hit.returned effect linked result outer
      (fun i lo hi => kept i (by unfold PolicyOp.base at lo; omega) (by omega))
  apply paid.pushBank (args := [0x15,sel]) (rest := rest) (xs := xs) address code writerCode
    entry space arena apart gap enough read state (by omega) stack hit.args hit.hit resume
  exact fun present decl data => pointer.pushBorrow hit stack paid.data.2.rows present decl
    data address rom

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
