import WalkExecRead
import WalkExecControl
import WalkExecLaunch

/-! Re-enter the packed dispatch table at any active cursor. Carry
  the advanced reader and the charged receipt in the very same
  memory in which the handler begins execution. -/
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

structure Instruction (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (program : List UInt8) (count addr : Nat)
    (bytes : List Nat) (work : Work) (calls : UInt32) (cur : Suspended) (fs : List Suspended)
    (b : UInt8) (bs : List UInt8) : Prop where
  args : TableArgs domain v w
  call : ExecCall v w site owner
  frame : DequeFrame domain v w caller pc m
  state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs
  hit : AtHandler text domain s start (site+214) w
    (fetched w (caller 11+cur.first) cur.len (poolBase v) b bs) m (WalkBatch.offset (poolBase v) b)

theorem MeterWrites.table (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc) :
    TableIntact v a m := fun k h => same.stack entry k (by omega)

theorem AtWalk.instruction
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (code : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (head : cur.rest program = b::bs) (normal : Pending (poolBase v) b)
    (funded : work.remaining.toNat ≠ 0) :
    debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w, let a := Batch.update w (consumed w cur.len b bs m) (Batch.unitCost work) (calls+1)
      Instruction text domain s v w caller pc a site start owner program count addr bytes
        (Batch.unitCost work) (calls+1) (cur.afterId program) fs b bs ∧
      TableIntact v a m ∧
      ∀ live, SharedDepth v m cur live → SharedDepth v a (cur.afterId program) live := by
  obtain ⟨⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩, state⟩ := walk
  obtain ⟨abi, reader⟩ := call.active args entry state.driver
  rw [head] at reader
  obtain ⟨meter, ptr⟩ := state.budget.meter (b := b) (bs := bs) entry call args abi
  obtain ⟨safe, sep⟩ := state.rom.separation args call entry
  have := entry.machine
  have := entry.room
  have := call.machine
  obtain ⟨paid, cost, t, stable, stack, _, run, hit, covered⟩ :=
    code.execute ready ram abi reader (by omega)
      (fun k lo hi => entry.mapped k (by omega) (by omega)) ptr call.execute normal
      meter funded sep (fun _ => ⟨state.rom.toRodata, safe⟩)
  obtain ⟨writes, advanced⟩ := call.consume args entry state.driver head
  have read := state.driven entry writes.driver advanced
  obtain ⟨update, charged⟩ := read.charged entry call.machine
  exact ⟨paid, w, ⟨args, call, frame.keepAboveReturns
    (fun k lo hi => (update.stack entry k hi).trans (writes k (by omega) (by omega))),
    charged, fuel+cost, t, stable, stack, _, steps.append run, hit, covered⟩,
    (update.table entry).trans writes.driver.table,
    fun _ shared => update.control entry
      (writes.driver.control shared state.driver.depth advanced.depth)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
