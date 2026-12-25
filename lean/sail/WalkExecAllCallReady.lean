import WalkExecAllCallBanks
import WalkExecAllArgSaved

/-! Data and control invariants at a call boundary, including caller slots hidden by shadows. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge Native.Execute

structure CallReady (e : Main) (lengths storage cursor : Nat) (callerRAM : RAM)
    (cur : Suspended) (frames : List Saved) (ids : List Nat) (st : State) (m : RAM) : Prop where
  regs : CallRegisters e.v m e.workspace e.width st.registers
  banks : ArgBanks e lengths storage st m
  saved : ArgSaved e m callerRAM
  live : LiveFrames e.v m cur frames ids
  idle : Inactive e.v m ids
  remaining : LiveStream e cursor st.stream
  stream : StreamCounters e.v m e.length cursor
  kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m
  metadata : Metadata e m st.curve st.cache
  words : ResultWords e.v e.initial e.budget st m
  bound : st.remaining ≤ e.budget.remaining.toNat
  clean : st.code = []

variable {e : Main} {lengths storage cursor slots p len : Nat}
  {callerRAM a m : RAM} {cur next : Suspended} {frames : List Saved}
  {ids : List Nat} {st : State}

/-- A nested call retains the existing clean or dirty register selection. -/
theorem CallReady.driver
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : CallWrites e.v a m) (depth : next.depth = cur.depth)
    (flags : ∀ i, e.v 2+10056 ≤ i → i < e.v 2+10060 → a i = m i) :
    CallReady e lengths storage cursor callerRAM next frames ids st a := by
  have held := same.registers space flags
  exact ⟨⟨same.regFields entry space ready.regs.fields, ready.regs.view.keep held⟩,
    ready.banks.driver entry space arena same, (ArgSaved.keep held).trans ready.saved,
    same.frames entry ready.live depth, same.idle entry ready.idle, ready.remaining,
    ready.stream.keep (fun i lo hi => same.machine entry i (by omega) (by omega)),
    same.caller ready.kept, same.metadata entry ready.metadata,
    ready.words.keep (fun i lo hi => same.machine entry i (by omega) (by omega)),
    ready.bound, ready.clean⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
