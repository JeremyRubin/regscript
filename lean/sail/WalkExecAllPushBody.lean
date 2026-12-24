import WalkExecAllPushCells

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
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-768 ∨ e.v 2+22576 ≤ e.workspace) :
    PushBody e lengths storage effects defs policy push := by
  intro k pos sel rest st s a z work calls cursor w xs t u m ptr paid _ enough pointer read hit state
  have data := paid.data.2
  have rows := data.rows
  cases head : st.banks with
  | nil => exact (rows.nonempty (by rw [head]; rfl)).elim
  | cons bank banks =>
    have present : st.banks[0]? = some bank := by rw [head]; rfl
    obtain ⟨b, first, live, decl⟩ := rows.row 0 bank present
    have sp : u 2+704 = e.v 2 := by
      have := hit.stack
      have := space.room
      have frame := hit.inner.sp
      unfold PolicyOp.base at frame
      omega
    apply paid.pushBank address rom code linked writerCode entry space arena enough pointer read
      hit state rows head decl live
    · intro pass
      obtain ⟨safe, headerRoom, room, mapped⟩ := pushGeometry (e := e) rows decl live data.backing
        arena apart gap pass
      exact ⟨safe, safe.target (u := u) (by omega) headerRoom room mapped⟩
    intro pass stack i dest out current safe borrowed writes
    exact data.pushed entry space arena gap head decl read pass (u := u) (by omega) current safe borrowed writes

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
