import WalkExecRoute

/-! Exclude the stack down to the MOVE writer, machine, workspace tables,
  register payloads and allocator storage from the caller's live bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

structure CallerByte (v : Registers) (workspace width k : Nat) : Prop where
  stack : k < v 2-768 ∨ v 2+22576 ≤ k
  machine : k < v 10 ∨ v 10+360 ≤ k
  tables : k < workspace+16 ∨ workspace+2046 ≤ k
  payload : k < workspace+4080 ∨ workspace+4080+15*width ≤ k

def CallerBytes (v : Registers) (workspace width owner size : Nat) (m a : RAM) :=
  ∀ k, CallerByte v workspace width k → (owner = 0 ∨ k < owner ∨ owner+size ≤ k) → a k = m k

variable {v caller : Registers} {m a : RAM} {workspace width owner size k n count storage p : Nat}
  {program : List UInt8} {work : Work}

theorem CallerByte.scanned (live : CallerByte v workspace width k)
    (writes : LocalWrites v a (arenaReference v caller m program work)) :
    clearLengths a workspace k = m k := by
  obtain ⟨stack, machine, tables, _⟩ := live
  rw [clearLengths, Link.fillBytes, if_neg (by omega), writes k (by omega),
    arenaReference, preflightRAM.keep (by omega), dequeInstalled.outside (by omega) (by omega)]

theorem CallerByte.ready (live : CallerByte v workspace width k) (small : count ≤ 255) :
    firstRAM v m workspace count storage p n k = m k := by
  obtain ⟨stack, _, tables, _⟩ := live
  rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega)
    (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
