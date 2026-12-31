import WalkExecAllArguments
import WalkExecAllArgBankKeep

/-! The call header consumes the opcode and routine ID. Both the
  extra BATCH debit and RESTORE mask leave the full deque and cursor
  view available for the first argument. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {k : Scope} {pos cursor lengths storage slots p len : Nat}
  {b id : UInt8} {bs : Bytes} {s : Cpu} {a z m : RAM} {w : Registers}
  {work : Work} {calls : UInt32} {st : State} {inv : DataInvariant}

theorem Paid.argRest
    (paid : Paid e inv k pos b (id::bs) st s a z work calls cursor w) :
    (k.reader e.activation e.dir (pos+2) bs).rest e.program = bs := by
  have head := paid.before.head
  have tail := Suspended.rest_after head
  rw [Scope.afterByte head] at tail
  have rest := Suspended.rest_after tail
  rw [Scope.afterByte tail] at rest
  exact rest

theorem recordRAM.keep (before : BeforeArgs e.v m a) (b id : UInt8) (work : Work) (calls : UInt32)
    (i : Nat) (stack : i < e.v 2-4000 ∨ e.v 2 ≤ i)
    (mask : i < e.v 2+10056 ∨ e.v 2+10058 ≤ i)
    (pos : i < e.v 2+10104 ∨ e.v 2+10112 ≤ i)
    (meter : i < e.v 10+16 ∨ e.v 10+28 ≤ i) :
    recordRAM e b id m work calls i = a i := by
  refine Eq.trans ?_ (before i stack pos meter)
  unfold recordRAM
  split
  · exact Batch.update_outside _ _ _ _ _ meter
  split
  · exact store_outside _ _ _ _ _ (by unfold poolBase; omega)
  rfl

theorem recordRAM.banks
    (data : ArgBanks e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (before : BeforeArgs e.v m a) (b id : UInt8) (work : Work) (calls : UInt32) :
    ArgBanks e lengths storage (recordState st b) (recordRAM e b id m work calls) := by
  have keep := recordRAM.keep (e := e) before b id work calls
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.machine
  have := data.cursors.length
  have := data.cursors.small
  have away := space.away
  unfold OutsideWrite at away
  refine data.transfer entry (depth := 4000) (by decide) space.away arena ?_ ?_ ?_ ?_ ?_
  · intro i lo hi
    unfold poolBase at lo hi
    exact keep i (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => keep i (by omega) (by omega) (by omega) (by omega)
  · exact fun i sp machine _ _ => keep i (by omega) (by omega) (by omega) (by omega)
  · unfold recordState; split <;> rfl
  have ages : (recordState st b).ages = st.ages := by unfold recordState; split <;> rfl
  rw [ages]
  exact data.cursors.keep (fun i lo hi => keep i (by omega) (by omega) (by omega) (by omega))
    (fun i lo hi => keep i (by omega) (by omega) (by omega) (by omega))

theorem Paid.recordBanks
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z
      work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (before : BeforeArgs e.v m a) :
    ArgBanks e lengths storage (recordState (dispatchState st) b)
      (recordRAM e b id m (Batch.unitCost work) (calls+1)) := by
  have cells := paid.data.2
  exact recordRAM.banks (st := dispatchState st)
    ⟨cells.banks,cells.rows,cells.backing,cells.fits,cells.cursors⟩ entry space arena before b id _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
