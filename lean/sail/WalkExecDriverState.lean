import WalkExecDriverData

/-! Model the current reader and every suspended range against the
  original wire. After a continuation ID the cursor advances by one
  only if there was an actual byte in this range. -/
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

variable {cur f : Suspended} {fs : List Suspended}

structure DriverState (domain : Nat → Prop) (v : Registers) (m : RAM) (origin : Nat)
    (program : List UInt8) (count : Nat) (cur : Suspended) (fs : List Suspended) : Prop where
  data : DriverData domain v m origin program count
  stack : ReturnStack v m fs
  current : Resumed v m origin cur
  depth : readLE m 4 (v 2+10548) = cur.depth
  bounds : cur.valid program
  valid : ∀ f ∈ fs, f.valid program

theorem DriverState.ready (state : DriverState domain v m origin program count cur fs) :
    returnReady v m f ↔ cur.pos = cur.len ∧ cur.depth = f.depth := by
  rw [returnReady, state.current.position, state.current.length, state.depth]

theorem DriverState.pop (state : DriverState domain v m origin program count cur (f::fs))
    (entry : DequeCaller domain v caller pc) (eq : cur.depth = f.depth)
    (remaining : ReturnStack v (returnRAM v m fs.length origin f) fs)
    (saved : Resumed v (returnRAM v m fs.length origin f) origin f) :
    DriverState domain v (returnRAM v m fs.length origin f) origin program count f fs := by
  refine ⟨state.data.keep entry .pop, remaining, saved, ?_,
    state.valid _ List.mem_cons_self, fun g mem => state.valid g (List.mem_cons_of_mem _ mem)⟩
  exact (read_same _ _ (fun k lo hi =>
    returnRAM.keep (by omega) (.inr (by omega)) (by omega))).trans (state.depth.trans eq)

def Suspended.rest (f : Suspended) (program : List UInt8) := f.reader.unread (program.drop f.first)

def Suspended.afterId (f : Suspended) (program : List UInt8) :=
  { f with pos := f.pos + min 1 (f.rest program).length }

theorem DriverState.afterId (state : DriverState domain v m origin program count f fs)
    (entry : DequeCaller domain v caller pc) (writes : VisitWrites v a m)
    (stack : ReturnStack v a fs) (pos : readLE a 8 (v 2+10104) = (f.afterId program).pos) :
    DriverState domain v a origin program count (f.afterId program) fs := by
  have length : (f.rest program).length = f.len-f.pos :=
    CSource.Reader.unread_length (state.data.source state.bounds).live
  refine ⟨state.data.keep entry writes.driver, stack, ⟨?_, ?_, pos⟩, ?_, ?_, state.valid⟩
  · exact (read_same _ _ (fun k lo hi => writes k (by omega) (by omega))).trans state.current.pointer
  · exact (read_same _ _ (fun k lo hi => writes k (by omega) (by omega))).trans state.current.length
  · exact (read_same _ _ (fun k lo hi => writes k (by omega) (by omega))).trans state.depth
  obtain ⟨cursor, stop⟩ := state.bounds
  exact ⟨by simp only [Suspended.afterId, length]; omega, stop⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
