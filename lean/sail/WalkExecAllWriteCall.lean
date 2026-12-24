import WalkExecAllState

/-! The common writer ABI. A handler supplies the borrowed bytes,
  destination and exact return address before choosing a storage path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

structure WriteCall (e : Main) (s : Cpu) (u : Registers) (m : RAM)
    (writer pc index p : Nat) (xs : Bytes) : Prop where
  fits : ∀ i, u i < 2^64
  link : u 1 = address pc
  machine : u 10 = e.v 10
  dst : u 11 = index
  ptr : u 12 = p
  len : u 13 = xs.length
  value : SourceOp.Borrow e.domain m p xs
  hit : ∃ fuel, Link.AtPC e.text e.domain s fuel writer u m

def WriteReturn (e : Main) (u : Registers) (m : RAM) (pc : Nat) :=
  ∀ {back r ok}, Batch.CallResult e.text e.domain back u pc r ok →
    WalkSpills e.v r m → (∀ i, u 2 ≤ i → i < e.v 2 → r i = m i) →
    AtStatus e.text e.domain back e.v e.caller e.pc r e.site e.owner (stepStatus ok.toNat)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
