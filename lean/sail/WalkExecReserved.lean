import WalkExecEffectMemory

/-! Run the paid RES1 or RES2 handler from the dispatch table
  through the shared status check. The argument is a single
  uninterpreted byte in the current range. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {x : UInt8}

def IsReserved (b : UInt8) := b = 0x5a ∨ b = 0x5b

theorem IsReserved.handled (op : IsReserved b) : Effect.handles b := by
  unfold Effect.handles
  rcases op with rfl | rfl <;> decide

theorem IsReserved.assigned (op : IsReserved b) :
    ∃ k, ReleaseEffectFields.kind b = some k ∧ (k.toNat = 30 ∨ k.toNat = 31) := by
  rcases op with rfl | rfl
  · exact ⟨30, rfl, .inl rfl⟩
  · exact ⟨31, rfl, .inr rfl⟩

theorem Instruction.reserved
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b (x::bs))
    (layout : Layout text start l) (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (op : IsReserved b) (head : cur.rest program = x::bs) :
    ∃ a, PolicyRead v a m ∧ AtStatus text domain s v caller pc a site owner 3 ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls
        (cur.afterId program) fs := by
  obtain ⟨k, assigned, allowed⟩ := op.assigned
  obtain ⟨t, _, frame, call, hit⟩ := step.policyCall layout code op.handled assigned
  have stack := call.stack entry space
  obtain ⟨abi, reader⟩ := step.call.active step.args entry step.state.driver
  have rd : t 11 = w 12 := call.reader.trans step.call.reader.symm
  rw [head, ← rd] at reader
  have := stack.top
  have := call.sp
  have := call.reader
  have := step.state.driver.bounds.2
  have := space.wire
  have := space.rom
  obtain ⟨u, same, accepted, back⟩ := handler.run hit stack (by rw [call.op]; exact allowed)
    (by rw [rd]; exact abi.header) (by omega) reader (by omega)
    step.state.rom.toRodata (by omega)
  let a := PolicyOp.ReservedRAM t m (caller 11+cur.first) cur.len (x::bs).length
  have writes : PolicyRead v a m := fun j scratch pos =>
    PolicyOp.ReservedRAM.keep stack (by omega) (by omega)
  have status := (frame.keep writes.spills).policyReturn code code.back same back
  rw [accepted] at status
  refine ⟨a, writes, status, writes.executed entry space step.state ?_⟩
  have pos := PolicyOp.ReservedRAM.pos (v := t) (m := m) (p := caller 11+cur.first)
    (by simp : 1 ≤ (x::bs).length) reader.fits reader.remaining
  rw [call.reader] at pos
  have length : (cur.rest program).length = cur.len-cur.pos :=
    CSource.Reader.unread_length (step.state.driver.data.source step.state.driver.bounds).live
  have := step.state.driver.bounds.1
  rw [head] at length
  exact pos.trans (by simp only [Suspended.afterId, head, List.length_cons] at *; omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
