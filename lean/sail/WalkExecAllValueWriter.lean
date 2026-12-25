import WalkExecAllWriteCall
import WalkExecAllConstantModel
import WalkExecAllConstant
import WalkExecAllBorrow

/-! The borrowed source for a value write must survive both the
  writer's own spill frame and a possible bank length update.
  A comparison can resume on a different CPU state between the
  header debit and the writer call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

def WriterSource (e : Main) (u : Registers) (p : Nat) (xs : Bytes) : Prop :=
  xs.length ≠ 0 →
    (u 2 ≤ p ∧ p+xs.length ≤ e.v 2) ∨
    (e.addr ≤ p ∧ p+xs.length ≤ e.addr+e.bytes.length) ∨
    (e.caller 11 ≤ p ∧ p+xs.length ≤ e.caller 11+e.program.length) ∨
    (∀ i, p ≤ i → i < p+xs.length → CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
        bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)) ∨
    (e.v 10+101 ≤ p ∧ p+xs.length ≤ e.v 10+325) ∨
    (0x1b3cc ≤ 0x1b078+e.bytes.length ∧
      ∃ lengths storage st a, Cells e lengths storage st a ∧
        SourcePointer e a lengths storage st xs p)

theorem WriterSource.sighash {e : Main} {u : Registers} (i : Fin 7) (d : CSource.Sighash.Digest) :
    WriterSource e u (SighashCache.slot e.v i) d.val := by
  intro _
  refine .inr (.inr (.inr (.inr (.inl ?_))))
  rw [d.property]
  exact SighashCache.slot.bounds e.v i

/-- The reference can predate segment pops. The later write call
    independently supplies a borrow of the same bytes in current RAM. -/
theorem SourcePointer.writerSource {e : Main} {u : Registers} {p lengths storage : Nat}
    {xs : Bytes} {st : State} {a : RAM} (pointer : SourcePointer e a lengths storage st xs p)
    (cells : Cells e lengths storage st a) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length) :
    WriterSource e u p xs :=
  fun _ => .inr (.inr (.inr (.inr (.inr ⟨rom, lengths, storage, st, a, cells, pointer⟩))))

def ValueWriter (e : Main) (lengths storage : Nat) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (writer : Nat) :=
  ∀ {k pos b} {args rest : Bytes} {st start s a z work calls cursor w m pc u p xs cost},
    Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st start a z work calls cursor w →
    WriteCall e s u m writer pc (b.toNat%16) p xs →
    ReadStep e.v m z →
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      (bodyCost (Batch.unitCost work) cost) (calls+1) (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack →
    (e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2) →
    WriterSource e u p xs →
    xs.length ≤ 520 → cost ≤ (dispatchState st).remaining →
    WriteReturn e u m pc →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {dispatchState st with remaining := (dispatchState st).remaining-cost} b xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
