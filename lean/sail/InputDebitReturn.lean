import InputDebitShort
import VerifierInputDebit
import InputCaller

/-! Once verify_input takes the shared failure exit the pooled caller
  consumes the balance and reports failure without reading a receipt. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {w r : Registers}
  {base fuel p : Nat}

def Rejected (domain : Nat → Prop) (s : Cpu) (r : Registers) :=
  ∃ fuel t regs a, Link.Runs text fuel s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
    Preserved r regs ∧ regs 10 = 0 ∧ Covers t a domain ∧ readLE a 4 (r 15) = 0 ∧ ZeroReceipt r a

theorem PooledStack.rejected (h : PooledStack domain base r m)
    (exit : ∃ t, Preserved (args r) t ∧ t 10 = 0 ∧ Link.AtPC text domain s fuel 21 t m) :
    Rejected domain s r := by
  obtain ⟨u, keep, bit, _, run, entry, ram⟩ := exit
  obtain ⟨z, regs, done, ready, abi, result, mem⟩ :=
    pooled_commit entry ram h.caller h.dest h.saved keep (.inl bit) h.mapped
  rw [bit] at mem
  exact ⟨_, z, regs, _, run.append done, ready, abi, result.trans bit, mem,
    balance_value r m 0 h.apart, h.cleared.failed⟩

theorem PooledStack.reject (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+261) w m)
    (fixed : Fixed base (args r) w) : Rejected domain s r :=
  h.rejected (input_debit.rejectRun input_return verifier_image hit h.input fixed)

theorem PooledFrame.short (h : PooledFrame domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+258) w m)
    (fixed : Fixed base (args r) w)
    (workspace : readLE m 8 (base+32) = p) (resident : Resident domain base p m) :
    Rejected domain s r := by
  obtain ⟨t, a, held, same, next⟩ := input_debit.shortRun input_workspace verifier_image hit
    h.input fixed (argsFit h.caller h.regs) workspace resident
  have zero : ZeroReceipt r a := h.retain fun k away => same k (by omega)
  exact (h.keep (fun k lo _ _ => same k (.inr lo)) zero).reject next held

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
