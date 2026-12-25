import SourceBorrow
import RegScript.ReleaseWords

/-! Interfaces of the two linked script number helpers. Each returns
  to its caller after changing only the designated output buffer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

def Decode (text : List Nat) (site : Nat) :=
  ∀ {domain s fuel w m pc p} {xs : List UInt8} {dst},
    Link.AtPC text domain s fuel site w m → w 1 = address pc →
    w 10 = p → w 11 = xs.length → w 12 = dst →
    SourceOp.Borrow domain m p xs → dst+8 < 2^64 → Mapped domain 8 dst →
    ∃ n t a, Preserved w t ∧ (∀ i, i < dst ∨ dst+8 ≤ i → a i = m i) ∧
      Link.AtPC text domain s n pc t a ∧
      match VM.CPolicyWord.decodeBits xs with
      | none => t 10 = 0
      | some x => t 10 = 1 ∧ readLE a 8 dst = x.toNat

def Encode (text : List Nat) (site : Nat) :=
  ∀ {domain s fuel w m pc dst} {x : UInt64},
    Link.AtPC text domain s fuel site w m → w 1 = address pc →
    w 10 = dst → w 11 = x.toNat → dst+9 < 2^64 → Mapped domain 9 dst →
    ∃ n t a, Preserved w t ∧ (∀ i, i < dst ∨ dst+9 ≤ i → a i = m i) ∧
      Link.AtPC text domain s n pc t a ∧
      t 10 = (VM.CPolicyEncode.encodeBits x).length ∧
      SourceOp.Borrow domain a dst (VM.CPolicyEncode.encodeBits x)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
