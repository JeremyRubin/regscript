import ExecExtensionWords

namespace RegScript.RV64.SailProof.ExtensionOp

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}


variable {machine pool banks lo hi reader : Nat}

structure Pool (domain : Nat → Prop) (machine pool banks : Nat) (m : RAM) : Prop where
  machineRoom : machine+352 ≤ 2^64
  field : Mapped domain 8 (machine+344)
  address : readLE m 8 (machine+344) = pool
  room : pool+1592 ≤ 2^64
  mapped : Mapped domain 1592 pool
  size : readLE m 4 (pool+1540) = banks
  small : banks ≤ 64

theorem Pool.keep (h : Pool domain machine pool banks m) (same : Unchanged lo hi reader a m)
    (machineHigh : hi ≤ machine) (poolHigh : hi ≤ pool)
    (machineAway : machine+352 ≤ reader ∨ reader+24 ≤ machine)
    (poolAway : pool+1592 ≤ reader ∨ reader+24 ≤ pool) :
    Pool domain machine pool banks a := by
  refine { h with address := ?_, size := ?_ }
  · exact (read_same _ _ (fun k lower upper => same k (by omega) (by omega))).trans h.address
  exact (read_same _ _ (fun k lower upper => same k (by omega) (by omega))).trans h.size

theorem Pool.read (h : Pool domain machine pool banks m) :
    rv.plus machine 344 = machine+344 ∧ rv.plus pool 1540 = pool+1540 ∧
    Mapped domain 4 (pool+1540) ∧ rv.signed 32 banks = banks := by
  have := h.machineRoom
  have := h.room
  have := h.small
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    fun k lo hi => h.mapped k (by omega) (by omega),if_pos (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp
