import InputCaller

/-! A null backing allocation writes the workspace error and returns
  directly. Show that both callers and the two workspace pointers still
  have their entry values at this distinct return site. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w r : Registers}
  {base p width owner size : Nat}
variable {program : List UInt8} {work : CSource.Charge.Work}

theorem Separate.cleared (space : Separate base p width 0 0)
    (sp : w 2 = base) (machine : w 10 = base+64)
    (writes : LocalWrites (dequeView w) a (arenaReference (dequeView w) w m program work)) :
    CallerMemory base p m (clearLengths a p) :=
  space.caller sp machine (fun _ live _ => live.scanned writes)

theorem CallerMemory.failed (before : CallerMemory base p m a)
    (space : Separate base p width 0 0)
    (h : PooledFrame domain base r m) (ptr : readLE m 8 (base+32) = p)
    (data : Resident domain base p m) (zero : ZeroReceipt r (allocationError a p)) :
    let z := allocationError a p
    PooledFrame domain base r z ∧ readLE z 8 (base+32) = p ∧ Resident domain base p z := by
  have := space.workspace
  have stack (k : Nat) (lo : base ≤ k) (hi : k < base+544) :
      allocationError a p k = a k := store_outside _ _ _ _ _ (by omega)
  obtain ⟨ws, resident, _⟩ := before.finish ptr data
  refine ⟨h.keep (fun k lo hi live =>
      (stack k lo hi).trans (before.stack k lo hi live)) zero,
    (read_same _ _ (fun k lo hi => stack k (by omega) (by omega))).trans ws,
    {resident with overflow := ?_, external := ?_}⟩
  · exact (read_same _ _ (fun k lo hi =>
      store_outside _ _ _ _ _ (by omega))).trans resident.overflow
  exact (read_same _ _ (fun k lo hi =>
    store_outside _ _ _ _ _ (by omega))).trans resident.external

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
