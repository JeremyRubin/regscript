import RegScript.CSourcePolicyExec
import RegScript.CSourcePolicy

namespace RegScript.CSource.PolicyExec
open Wire

theorem Supports.ordinary {dst kind args} (h : Supports dst kind args) :
    ¬ (dst ≠ 0 ∧ requiresZero kind = true) ∧ kind.toNat ≠ 20 ∧ kind.toNat ≠ 27 := by
  cases h <;> simp [requiresZero_eq, CPolicyFrame.requiresZero]

theorem Supports.framed {dst kind args} (h : Supports dst kind args) (header : UInt8)
    (family : header.toNat / 16 = 11) (destination : header.toNat % 16 = dst) (tail : Bytes) :
    frame header ((kind :: args) ++ tail) = some (.op (kind :: args) tail) := by
  have marker := h.ordinary.1
  have zero : dst = 0 → header = 0xb0 := by
    intro z
    apply UInt8.toNat_inj.mp
    change header.toNat = 176
    omega
  have noMarker : (header != 0xb0 && CPolicyFrame.requiresZero kind) = false := by
    rw [← requiresZero_eq]
    by_cases z : dst = 0
    · simp [zero z]
    · cases rz : requiresZero kind <;> simp_all
  change frame header (kind :: (args ++ tail)) = _
  rw [CPolicyFrame.instruction_eq _ _ _ family, noMarker]
  have fixed : CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind (args ++ tail) =
      Wire.fixed (kind :: args).length ((kind :: args) ++ tail) := by
    cases h <;> first | rfl | skip
    case load enc =>
      cases enc with
      | secp | p521 => rfl
      | explicit w fields nz len =>
        change CPolicyFrame.framed 6 0x23 ((w :: fields) ++ tail) = _
        simp [CPolicyFrame.framed, nz, CurveLoad.Encoding.bytes, len, Nat.add_comm]
        congr 1 <;> omega
    case const v n len parse =>
      have rest := congrArg List.length (Literal.compact_suffix parse)
      have room := PolicyRead.compact_room parse
      simp only [List.length_drop] at rest
      have total : args.length = compactWidth n + n := by omega
      change CPolicyFrame.framed 4 0 (args ++ tail) = _
      simp only [CPolicyFrame.framed, Literal.compact_append parse tail, bind, Option.bind_some, List.length_cons, total]
      congr 1 <;> omega
  simp [fixed, CPolicyFrame.fixed_prefix]

end RegScript.CSource.PolicyExec
