import WalkExecConstants

/-! A complete scan cannot have an immediate success marker as
  the first main header. The funded dispatch therefore reaches
  an instruction handler with the checked debit and spill frame. -/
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

variable {calls : UInt32} {b : UInt8} {bs : List UInt8}

theorem firstPending (decision : preflightDecision program work = .inr dir)
    (head : dir.main = b::bs) : Pending (poolBase v) b := by
  refine ⟨by intro h; unfold poolBase at h; omega, ?_⟩
  intro _ marked
  obtain ⟨_, _, _, _, _, _, body⟩ := preflightDecision.complete decision
  rw [ReleaseControl.scan, head, List.length_cons, ReleaseControl.scanRange,
    packed_frame dir none 0 bs marked] at body
  contradiction

def dispatchRAM (w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8)
    (work : Work) (calls : UInt32) :=
  Batch.update w (consumed w (b::bs).length b bs m) (Batch.unitCost work) (calls+1)

def FirstHandler (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner p : Nat) (b : UInt8) (bs : List UInt8)
    (work : Work) (calls : UInt32) :=
  ∃ w, TableArgs domain v w ∧ ExecCall v w site owner ∧
    DequeFrame domain v w caller pc (dispatchRAM w m b bs work calls) ∧
    ExecBudget v (dispatchRAM w m b bs work calls) (Batch.unitCost work) (calls+1) ∧
    AtHandler text domain s start (site+214) w
      (fetched w p (b::bs).length (poolBase v) b bs) (dispatchRAM w m b bs work calls)
      (WalkBatch.offset (poolBase v) b)

theorem ExecBudget.paid (budget : ExecBudget v m work calls)
    (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc) (abi : Caller domain w (site+214) p (b::bs).length) :
    ExecBudget v (dispatchRAM w m b bs work calls) (Batch.unitCost work) (calls+1) := by
  obtain ⟨spent, balance, number⟩ := Batch.update_values w (consumed w (b::bs).length b bs m)
    (Batch.unitCost work) (calls+1)
  unfold dispatchRAM
  constructor <;> rw [← call.machine]
  · exact spent
  · exact balance
  · exact number
  exact (read_same _ _ (fun k lo hi => Batch.update_outside _ _ _ _ _ (by omega))).trans
    (budget.meter (b := b) (bs := bs) entry call args abi).2

theorem FirstExec.dispatch
    (first : FirstExec text domain s v caller pc (execRAM v m p (b::bs).length) site start owner)
    (code : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (data : ExecWire domain v (execRAM v m p (b::bs).length) p (b::bs))
    (budget : ExecBudget v (execRAM v m p (b::bs).length) work calls)
    (rom : ExecConstants domain v (execRAM v m p (b::bs).length) addr bytes)
    (normal : Pending (poolBase v) b) (funded : work.remaining.toNat ≠ 0) :
    FirstHandler text domain s v caller pc (execRAM v m p (b::bs).length) site start owner p b bs
      work calls := by
  obtain ⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩ := first
  have abi := call.asCaller args entry data
  have reader := call.operand args data
  obtain ⟨meter, ptr⟩ := budget.meter (b := b) (bs := bs) entry call args abi
  obtain ⟨safe, sep⟩ := rom.separation args call entry
  have := entry.machine
  have := entry.room
  have := entry.high
  have := entry.top
  have := call.machine
  obtain ⟨_, cost, t, stable, stack, _, run, hit, covered⟩ :=
    code.execute ready ram abi reader (by omega)
      (fun k lo hi => entry.mapped k (by omega) (by omega)) ptr call.execute normal
      meter funded sep (fun _ => ⟨rom.toRodata, safe⟩)
  refine ⟨w, args, call, frame.keepSpills ?_, budget.paid call args entry abi,
    fuel+cost, t, stable, stack, _, steps.append run, hit, covered⟩
  intro k lo hi
  rw [dispatchRAM, Batch.update_outside _ _ _ _ _ (by omega)]
  exact call.consumedLocal args abi k (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
