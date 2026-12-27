import WalkExecBatchCode
import WalkExecWire

/-! Derive the batch visitor's call and reader contracts from the
  resumed span. The active range can end before the wire does,
  including in the middle of an enclosing branch or loop. -/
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

variable {f : Suspended} {wire : List UInt8}

def Suspended.reader (f : Suspended) : CSource.Reader := ⟨⟨some 0, f.len⟩, f.pos⟩

structure BatchSource (domain : Nat → Prop) (v : Registers) (m : RAM) (origin : Nat)
    (f : Suspended) (wire : List UInt8) (count : Nat) : Prop where
  window : f.pos ≤ f.len ∧ f.len ≤ wire.length
  bytes : ExecWire domain v m (origin+f.first) wire
  pool : readLE m 8 (v 10+344) = poolBase v
  directory : Batch.Directory domain m (poolBase v) count

theorem BatchSource.live (data : BatchSource domain v m origin f wire count) :
    f.reader.Live wire (2^64-1) := by
  have := data.window
  have := data.bytes.small
  exact ⟨data.window.1, by change f.len ≤ _; omega, by simpa [Suspended.reader] using data.window.2,
    by simp [Suspended.reader]⟩

theorem BatchSource.operand (data : BatchSource domain v m origin f wire count)
    (saved : Resumed v m origin f) (entry : DequeCaller domain v caller pc) :
    OperandReader (v 2+10088) (origin+f.first) f.len m (f.reader.unread wire) := by
  have := data.bytes.range
  have := data.bytes.outside
  have := data.window
  have := entry.top
  have := entry.fits 2
  have size : (f.reader.unread wire).length = f.len - f.pos := CSource.Reader.unread_length data.live
  have eq : f.len - (f.reader.unread wire).length = f.pos := by omega
  refine ⟨by omega, by omega, by omega, by omega, saved.pointer, saved.length, ?_, ?_⟩
  · rw [eq]; exact saved.position
  intro i b found
  rw [eq, Nat.add_assoc (origin+f.first)]
  apply data.bytes.bytes
  simp only [Suspended.reader, CSource.Reader.unread, Option.getD_some, Nat.zero_add,
    List.getElem?_take, List.getElem?_drop] at found
  split at found
  · exact found
  contradiction

theorem BatchCall.first (call : BatchCall v w site) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc) (pool : readLE m 8 (v 10+344) = poolBase v) :
    Batch.First domain w m (poolBase v) (site+253) := by
  have := entry.low
  have := entry.top
  have := entry.machine
  have := entry.room
  have := entry.high
  have := call.machine
  have := args.sp
  refine ⟨⟨args.fits, by omega, call.link, ?_, by omega, ?_, .inr (by omega), ?_⟩,
    .inr (.inl call.kind), ?_⟩
  · unfold Batch.base
    exact fun k lo hi => entry.stack k (by omega) (by omega)
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  · rw [call.machine]; exact pool
  intro restore
  have := call.kind
  omega

theorem BatchSource.input {more : Bool} (data : BatchSource domain v m origin f wire count)
    (entry : DequeCaller domain v caller pc) (saved : Resumed v m origin f)
    (stack : w 2 ≤ v 2 ∧ v 2 ≤ w 2+112) (reader : w 11 = v 2+10088)
    (continuation : w 14 = more.toNat) :
    Batch.Separate w (poolBase v) (origin+f.first) f.len ∧
      Batch.Input domain (Batch.fromCaller w (poolBase v)) m wire f.reader
        (origin+f.first) count more := by
  have := data.bytes.outside
  have := data.window
  have := entry.top
  have := entry.fits 2
  have := entry.low
  have sp : Batch.fromCaller w (poolBase v) 2 = w 2 - 176 := rfl
  have rd : Batch.fromCaller w (poolBase v) 8 = v 2+10088 := reader
  have flag : Batch.fromCaller w (poolBase v) 20 = more.toNat := continuation
  have pool : Batch.fromCaller w (poolBase v) 24 = v 2+8184 := rfl
  refine ⟨⟨.inr (by omega), ?_, .inr (by unfold poolBase; omega)⟩,
    data.live, rd.symm ▸ data.operand saved entry, ?_, ?_, by omega, ?_, by omega, ?_, ?_⟩
  · unfold Batch.base; omega
  · exact fun k lo hi => entry.stack k (by omega) (by omega)
  · intro _
    change Mapped domain f.len _
    exact fun k lo hi => data.bytes.mapped k (by omega) (by omega)
  · exact fun k lo hi => entry.stack k (by omega) (by omega)
  · rw [flag]; cases more <;> rfl
  intro _ _ _ _
  exact ⟨data.directory, .inl (by omega), .inr (by omega)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
