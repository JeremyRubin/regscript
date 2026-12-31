import ExecExtensionTrimCode
import RegScript.Deque

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


def keptStart (first cap front left : Nat) :=
  if left = 0 then 0 else Deque.index first front cap

def checked (first cap count front back : Nat) : Option (Nat × Nat) :=
  if front ≤ count ∧ back ≤ count-front then
    some (keptStart first cap front (count-front-back), count-front-back)
  else none

theorem regionBits (tag : UInt8) : rv.mask tag.toNat 64 = (tag &&& 64).toNat ∧
    rv.mask tag.toNat 63 = (tag &&& 63).toNat ∧ (tag &&& 63).toNat < 64 ∧
    (127 < tag.toNat ↔ tag &&& 128 ≠ 0) :=
  by
    have bits : ∀ i : Fin 256, i.val &&& 63 < 64 ∧ (127 < i.val ↔ i.val &&& 128 ≠ 0) := by
      decide +kernel
    rw [UInt8.toNat_and, UInt8.toNat_and, Ne, ← UInt8.toNat_inj, UInt8.toNat_and]
    exact ⟨rfl, rfl, bits tag.toFin⟩

theorem offset (small : id < 64) (room : pool+1592 ≤ 2^64) :
    rv.plus pool (rv.minus (rv.left id 5) (rv.left id 3)) = pool + 24 * id := by
  have delta : rv.minus (rv.left id 5) (rv.left id 3) = 24 * id :=
    (show ∀ i : Fin 64, rv.minus (rv.left i.val 5) (rv.left i.val 3) = 24 * i.val by
      decide +kernel) ⟨id,small⟩
  rw [delta]
  exact Nat.mod_eq_of_lt (by omega)

structure Valid (first cap count front back : Nat) : Prop where
  pos : first < cap
  live : count ≤ cap
  limit : cap ≤ 520000
  pre : front ≤ count
  post : back ≤ count-front


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
