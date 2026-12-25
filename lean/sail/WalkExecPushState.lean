import WalkExecPushMemory
import WalkExecInitial

/-! Prove the stack and reader invariants consumed by the driver
  after a successful call. An empty callee is immediately eligible
  for a pop, regardless of the caller's enclosing walk depth. -/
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

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {id : Nat} {live peak : RoutineDepth.Frames}
variable {first len : Nat}

def calleeReader (cur : Suspended) (first len : Nat) : Suspended :=
  ⟨first, len, 0, cur.depth, false⟩

theorem DriverData.pushed (data : DriverData domain v m origin program count)
    (entry : DequeCaller domain v caller pc) (rd : w 11 = v 2+10088) (small : n < 255) :
    DriverData domain v (pushRAM v w m n cur p size) origin program count := by
  obtain ⟨low, high⟩ := returnAddress.bound (v := v) small
  have := data.bytes.outside
  have := entry.top
  have := entry.high
  have := entry.machine
  apply data.preserved
  all_goals exact fun k lo hi => pushRAM.keep rd (by omega) (by omega) (by omega)

theorem pushRAM.reader (rd : w 11 = v 2+10088)
    (fits : origin+first < 2^64) (short : len < 2^64) :
    Resumed v (pushRAM v w m n cur (origin+first) len) origin (calleeReader cur first len) := by
  unfold pushRAM Batch.pushedReader
  dsimp only
  rw [rd]
  constructor
  · exact (Batch.enterReader.fields fits short).1
  · exact (Batch.enterReader.fields fits short).2.1
  · exact (Batch.enterReader.fields fits short).2.2

theorem DriverState.push (state : DriverState domain v m origin program count cur fs)
    (entry : DequeCaller domain v caller pc) (rd : w 11 = v 2+10088)
    (small : fs.length < 255) (depth : cur.depth < 256) (span : first+len ≤ program.length) :
    DriverState domain v (pushRAM v w m fs.length cur (origin+first) len)
      origin program count (calleeReader cur first len) (suspendedCaller w cur::fs) := by
  have := state.data.bytes.range
  have := state.data.bytes.small
  have := state.bounds.1
  have := state.bounds.2
  have := returnAddress.bound (v := v) small
  refine ⟨state.data.pushed entry rd small, state.stack.push rd small (by omega) (by omega)
    (by omega) depth, pushRAM.reader rd (by omega) (by omega), ?_, ⟨Nat.zero_le _, span⟩, ?_⟩
  · exact (read_same _ _ (fun k lo hi =>
      pushRAM.keep rd (by omega) (by omega) (by omega))).trans state.depth
  intro g mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact state.bounds
  exact state.valid g old

theorem DriverState.emptyCall (state : DriverState domain v m origin program count cur fs)
    (entry : DequeCaller domain v caller pc) (rd : w 11 = v 2+10088)
    (small : fs.length < 255) (depth : cur.depth < 256) (span : first ≤ program.length) :
    let a := pushRAM v w m fs.length cur (origin+first) 0
    returnReady v a (suspendedCaller w cur) ∧
      Resumed v (returnRAM v a fs.length origin (suspendedCaller w cur)) origin cur := by
  have pushed := state.push (len := 0) (first := first) entry rd small depth span
  have rows := pushed.stack.rows
  rw [ReturnRows] at rows
  have := state.data.bytes.range
  have := state.bounds.2
  have fits : origin+(suspendedCaller w cur).first < 2^64 := by
    change origin+cur.first < _
    omega
  exact ⟨pushed.ready.mpr ⟨rfl, rfl⟩, ⟨(rows.1.resumed fits).pointer,
    (rows.1.resumed fits).length, (rows.1.resumed fits).position⟩⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
