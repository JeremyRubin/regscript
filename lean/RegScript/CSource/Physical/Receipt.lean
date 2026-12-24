import RegScript.CSourceReleaseBody
import RegScript.CSource.Physical.Effects
import RegScript.CSourceReleaseBody

namespace RegScript.CSource.PhysicalReceipt
open PooledEntry

/-- Keep the entry debit as a base and the body debits as a native running
counter. Both embeddings represent precisely the same uint32 updates. -/
def withBase (base : UInt32) (w : Charge.Work) : Charge.Work := ⟨base+w.spent,w.remaining⟩

theorem debit_base (base : UInt32) (n : Nat) (w : Charge.Work) :
    (Charge.debit n w).map (fun (ok,next) => (ok,withBase base next)) =
      Charge.debit n (withBase base w) := by
  rw [Charge.debit_eq,Charge.debit_eq]
  by_cases high : n > w.remaining.toNat <;> simp [withBase,high,UInt32.add_assoc]

def initial (n : UInt32) : Charge.Funded n.toNat :=
  ⟨⟨⟨0,n⟩,by simpa using n.toNat_lt⟩,by simp⟩

variable {backing : BatchCursor.Storage} {bankBytes : Nat}

def observe (e : Receipt) (m : Physical.Machine ⟨e.remaining.toNat,backing,bankBytes⟩) : Receipt :=
  {spent := e.spent+m.balance.work.spent,remaining := m.balance.work.remaining,
   dispatches := m.dispatched.native,hashCalls := m.hashCalls.native,hashBlocks := m.hashBlocks.native}

theorem observe_eq (e : Receipt) (m : Physical.Machine ⟨e.remaining.toNat,backing,bankBytes⟩) :
    observe e m = ReleaseInterpreter.bodyReceipt e (Physical.view m) := by
  have sum := m.balance.total_eq
  dsimp only at sum
  have paid : e.remaining.toNat-m.balance.work.remaining.toNat = m.balance.work.spent.toNat := by omega
  simp [observe,ReleaseInterpreter.bodyReceipt,Physical.view,paid,m.dispatched.exact_count,
    m.hashCalls.exact_count,m.hashBlocks.exact_count]

/-- Before ordinary instruction execution the only paid work is admission
and the bank and routine declarations. Telemetry still equals zero. -/
def early (e : Receipt) (b : Charge.Funded e.remaining.toNat) : Receipt :=
  {spent := e.spent+b.work.spent,remaining := b.work.remaining}

theorem early_eq (e : Receipt) (b : Charge.Funded e.remaining.toNat) (d : ReleaseDirectory.Directory)
    (stream : Bytes) : early e b = ReleaseInterpreter.bodyReceipt e
      (ReleaseInterpreter.initial d stream b.work.remaining.toNat) := by
  have sum := b.total_eq
  have paid : e.remaining.toNat-b.work.remaining.toNat = b.work.spent.toNat := by omega
  simp [early,ReleaseInterpreter.bodyReceipt,ReleaseInterpreter.initial,paid]

end RegScript.CSource.PhysicalReceipt
