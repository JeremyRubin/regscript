import WalkDequeInitial

/-! Start at run_deque_program with only the caller arguments and
  memory. The host continuations account for the initial zero fill
  and every cursor fill that the linked code actually invokes. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

theorem DequeStart.preflight (start : DequeStart (loadLinked text 0) site)
    (code : LayoutCode text site addr bytes)
    (entry : Ready s caller (ptr (site-365))) (ram : Covers s m domain)
    (input : DequeInput domain v caller pc m program addr bytes work workspace) :
    LayoutResult text domain s v caller pc (dequeInstalled v caller m) site
      program (caller 11) addr bytes work := by
  apply start.begin code.header.image input.toDequeCaller entry ram
  intro back t hit live
  exact code.preflight (input.table live hit) input.bounds input.reader hit input.header
    (input.frame live m) (live.length.trans input.length)

theorem DequeCaller.view (args : DequeCaller domain v caller pc) :
    dequeView caller 2 = v 2 ∧ dequeView caller 10 = v 10 ∧ dequeView caller 12 = v 12 := by
  have := args.top
  have := args.state
  simp only [dequeView, put, show (2 : Nat) ≠ 12 by decide, show (10 : Nat) ≠ 12 by decide,
    show (10 : Nat) ≠ 2 by decide, ↓reduceIte]
  exact ⟨by omega, args.machine.symm, by omega⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
