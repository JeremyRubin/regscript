import WalkExecStoreRun
import WalkExecAssigns

/-! Thread actual memmove returns through an assignment prefix.
  If a later debit fails, earlier stores have already taken effect. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}
open SourceOp ReleaseInterpreter
variable {dir : ReleaseControl.Directory} {stream : List UInt8} {cost fee ticks length pos : Nat}
  {initial : RAM} {answer : Option ReleaseMachine.State}
  {host : ReleaseMachine.Host} {services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State}
variable {tail : List UInt8} {final : Register → Bytes} {n : Nat}

theorem StoreWrites.preserve (writes : StoreWrites v workspace width a m)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (clear : readLE m 2 (v 2+10056) = 0) : readLE a 2 (v 2+10056) = 0 := by
  have := space.cells
  have := entry.machine
  have := entry.top
  have := entry.high
  exact (read_same _ _ fun k lo hi =>
    writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans clear

theorem Assigns.execute {price : Nat}
    (seq : Assigns width bs tail file final price n)
    (before : AtRange text domain s v caller pc site start owner program count 0x1b078 bytes
      cur [] [] [] m work calls)
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-768 ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m [])
    (clear : readLE m 2 (v 2+10056) = 0)
    (head : cur.rest program = bs) :
    Link.ThroughMoves text domain (fun back => ∃ z, StoreWrites v workspace width z m ∧
      if work.remaining.toNat < price then ThroughFree text domain back v caller pc z site owner false
      else ∃ f : Suspended, f.rest program = tail ∧
        AtRange text domain back v caller pc site start owner program count 0x1b078 bytes
          f [] [] [] z (bodyCost work price) (calls+n.toUInt32) ∧
        CallRegisters v z workspace width final ∧ Inactive v z []) s := by
  induction seq generalizing s cur m work calls with
  | done =>
    apply Link.ThroughMoves.done
    refine ⟨m, (RangeWrites.refl v m).store, ?_⟩
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact ⟨cur, head, by simpa [bodyCost] using before, regs, idle⟩
  | @step b sel bs tail file final xs price n family dst value rest ih =>
    have run := before.assign code move linked registers endPtr entry space arena gap apart (by simp) regs idle
      family dst (by simp [ordinarySlot, clear]) clear value head
    split at run
    · rename_i short
      obtain ⟨z, writes, done⟩ := run
      exact .done ⟨z, writes.store, by rw [if_pos (by omega)]; exact done⟩
    rename_i paid
    apply run.bind
    rintro back ⟨a, writes, step, updated, idle'⟩
    have more := ih step updated idle' (writes.preserve entry space clear)
      (Suspended.rest_assign head)
    apply more.map
    rintro cpu ⟨z, same, done⟩
    refine ⟨z, same.trans writes, ?_⟩
    have fits : (bodyCost work (1+VM.units xs.length)).remaining.toNat < price ↔
        work.remaining.toNat < 1+VM.units xs.length+price := by
      rw [bodyCost.remaining (by omega)]
      omega
    have tick : (n+1).toUInt32 = 1+n.toUInt32 := by
      rw [Nat.add_comm]
      exact UInt32.ofNat_add _ _
    rw [tick, ← UInt32.add_assoc]
    simp only [fits, bodyCost.add] at done
    exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
