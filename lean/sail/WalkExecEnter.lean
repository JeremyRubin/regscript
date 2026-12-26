import WalkExecRecord
import WalkExecVisitCharge

/-! Lift the linked push to a full callee state. The updated reader
  and return row coexist with the same receipt, directory, jump
  table and control depth. -/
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

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}
variable {id arity : UInt8} {first len mask : Nat} {peak : RoutineDepth.Frames}

theorem pushRAM.intact (reader : w 11 = v 2+10088) (small : n < 255) :
    TableIntact v (pushRAM v w m n cur p size) m := by
  have := returnAddress.bound (v := v) small
  exact fun k h => pushRAM.keep reader (by omega) (by omega) (by omega)

theorem ExecutionState.enter
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (reader : w 11 = v 2+10088) (small : fs.length < 255)
    (driver : DriverState domain v (pushRAM v w m fs.length cur p size) origin program count f gs) :
    ExecutionState domain v (pushRAM v w m fs.length cur p size) origin program count
      addr bytes work calls f gs := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have := state.rom.outside.1
  have := returnAddress.bound (v := v) small
  refine ⟨driver, state.budget.keep ?_, state.rom.keep ?_, state.outside⟩
  · exact fun k lo hi => pushRAM.spills reader small (by omega)
  exact fun k lo hi => pushRAM.keep reader (by omega) (by omega) (by omega)

def Entered (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (live peak : RoutineDepth.Frames)
    (b : UInt8) (first len : Nat) :=
  if Batch.admitted fs.length count live peak then
    ∃ w, let a := pushRAM v w m fs.length cur (caller 11+first) len
      let active := calleeReader cur first len
      let stack := { cur with batch := decide (b = 0x5d) }::fs
      DirectCall v w start b ∧ TableIntact v a m ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls active stack ∧
      SharedDepth v a active live ∧
      AtLoop text domain s v caller pc a site owner ∧
      Driven text domain s v caller pc a site start owner l (caller 11) program count
        (drive program count stack active)
  else ThroughFree text domain s v caller pc m site owner false

theorem WalkCaller.invoke
    (saved : WalkCaller domain v w t caller pc m site owner)
    (call : DirectCall v (callee start t) start b)
    (ready : Batch.InCall text domain s (callee start t) r (start+277) (poolBase v)
      (row v id.toNat) m (l.start+97))
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (shared : SharedDepth v m cur live)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (invoke : Batch.Invoke text l) (entry : DequeCaller domain v caller pc)
    (target : Callee v m (caller 11) program count id.toNat first len peak) :
    Entered text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live peak b first len := by
  have out := call.toVisitor.invoke entry invoke ready state.driver shared target
  unfold AfterCall at out
  unfold Entered
  split
  · rename_i pass
    rw [if_pos pass] at out
    obtain ⟨result, pushed, kept⟩ := out
    have small : fs.length < 255 := Nat.lt_of_lt_of_le pass.1 state.driver.data.directory.small
    have back := (saved.keep (pushRAM.walkSpills call.reader small)).returned code result
    have more : AtStatus text domain s v caller pc _ site owner 3 := back
    have loop := more.more driver.status driver.image
    have next := loop.run driver entry pushed
    have mark : suspendedCaller (callee start t) cur = {cur with batch := decide (b = 0x5d)} := by
      simp only [suspendedCaller, call.byte,
        show b.toNat = 93 ↔ b = 0x5d from UInt8.toNat_inj (b := 0x5d)]
    have full := state.enter entry call.reader small pushed
    rw [mark] at full next
    exact ⟨_, call, pushRAM.intact call.reader small, full, kept, loop, next⟩
  rename_i fail
  rw [if_neg fail] at out
  exact saved.failed code driver out

theorem AtArguments.nullary
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id 0)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (invoke : Batch.Invoke text l) (entry : DequeCaller domain v caller pc)
    (target : Callee v m (caller 11) program count id.toNat first len peak) :
    Entered text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live peak b first len := by
  obtain ⟨state, shared, w, t, _, saved, call, inputs⟩ := args
  obtain ⟨_, ready⟩ := argumentsEmpty inputs
  exact saved.invoke call ready state shared code driver invoke entry target

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
