import VerifierFetch
import Zstd.Huffman.WeightVerifier
import ZstdBlockReturn

/-! A fresh resident frame cannot reuse a prior tree. A new tree
    first checks the presence and encoding of the weight byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {a : RAM}
  {fuel work header : Nat}

private theorem weightSign (b : Nat) (ok : b < 256) :
    rv.signedKey (rv.signed 8 b) < rv.signedKey 0 ↔ ¬ b < 128 := by
  have hi := Nat.xor_div_two_pow (a := sx 8 b) (b := 2^63) (n := 63)
  rw [Nat.div_self (by decide)] at hi
  change sx 8 b ^^^ 2^63 < 2^63 ↔ _
  by_cases small : b < 128
  · rw [show sx 8 b / 2^63 = 0 by unfold sx; split <;> omega,Nat.zero_xor] at hi
    omega
  rw [show sx 8 b / 2^63 = 1 by unfold sx; split <;> omega,Nat.xor_self] at hi
  omega

theorem zstdNoTree (hit : Link.AtPC text domain s fuel (ZstdPC.block+211) t a)
    (fits : t 10+8 < 2^64) (mapped : Mapped domain 4 (t 10+8))
    (noTree : readLE a 4 (t 10+8) = 0) :
    Link.AtPC text domain s (fuel+2) (ZstdPC.block+503) (put t 11 0) a := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code,zstd_weights.tree,show rv.plus (t 10) 8 = t 10+8 from Nat.mod_eq_of_lt fits]
  exact Link.Reaches.load mapped noTree (Link.Reaches.tail _ _ _ _)

theorem zstdWeightEmpty (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t a)
    (empty : t 23 = 0) : Link.AtPC text domain s (fuel+1) (ZstdPC.block+502) t a := by
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code,zstd_weights.empty,if_pos empty]
  exact Link.Reaches.tail _ _ _ _

structure WeightHeader (w t : Registers) (header work : Nat) : Prop where
  kept : ∀ i, i ∉ [20,21,22,23] → t i = w i
  workspace : t 20 = work
  byte : t 21 = rv.signed 8 header
  data : t 22 = w 12+1
  remaining : t 23 = w 23-1

theorem WeightHeader.fixed {j : Registers} (desc : WeightHeader t j header work)
    (prev : Fixed w t) : Fixed w j := by
  refine ⟨(desc.kept 2 (by decide)).trans prev.stack,?_⟩
  intro i quiet other free
  refine (desc.kept i ?_).trans (prev.kept i quiet other free)
  simp [slots] at free
  simp
  omega

private theorem weightRegs.values (op : Alu) (t : Registers) (header work : Nat) :
    let j := weightRegs op t header work
    (∀ i, i ∉ [20,21,22,23] → j i = t i) ∧ j 20 = work ∧ j 21 = op.signed 8 header ∧
      j 22 = op.plus (t 12) 1 ∧ j 23 = op.plus (t 23) (2^64-1) := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro i free
  simp at free
  simp only [weightRegs,put,free,↓reduceIte]

private theorem weightRegs.state (header work : Nat) (live : 0 < t 23)
    (fit : t 12+t 23 < 2^64) : WeightHeader t (weightRegs rv t header work) header work := by
  obtain ⟨kept,workspace,byte,data,len⟩ := weightRegs.values rv t header work
  refine ⟨kept,workspace,byte,data.trans (Nat.mod_eq_of_lt (by omega)),len.trans ?_⟩
  change (t 23+(2^64-1))%2^64 = t 23-1
  omega

private theorem WeightCode.readHeader {text : List Nat}
    (code : WeightCode (loadLinked text 0) ZstdPC.block) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t a)
    (live : 0 < t 23) (fit : t 12+t 23 < 2^64) (mapped : Mapped domain 1 (t 12))
    (frame : t 10 < 2^64) (base : Mapped domain 8 (t 10))
    (tag : readLE a 1 (t 12) = header) (ptr : readLE a 8 (t 10) = work) :
    ∃ j, WeightHeader t j header work ∧ Link.AtPC text domain s (fuel+6)
      (if header < 128 then ZstdPC.block+85 else ZstdPC.block+281) j a := by
  have start : Link.AtPC text domain s (fuel+1) (ZstdPC.block+80) t a := by
    apply hit.then_segment image (by decide)
    rw [code.empty,if_neg (Nat.ne_of_gt live)]
    exact Link.Reaches.tail _ _ _ _
  have small : header < 256 := by rw [← tag]; exact read_fits a 1 _
  refine ⟨weightRegs rv t header work,weightRegs.state header work live fit,?_⟩
  apply start.then_segment image (k := 5) (by decide)
  rw [code.sign,show rv.plus (t 12) 0 = t 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (t 10) 0 = t 10 from Nat.mod_eq_of_lt frame]
  refine Link.Reaches.load mapped tag (Link.Reaches.load base ptr ?_)
  dsimp only
  rw [(weightRegs.state header work live fit).byte]
  by_cases raw : header < 128
  · rw [if_pos raw,if_neg (fun lt => (weightSign header small).mp lt raw)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg raw,if_pos ((weightSign header small).mpr raw)]
  exact Link.Reaches.tail _ _ _ _

theorem zstdWeightHeader (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t a)
    (live : 0 < t 23) (fit : t 12+t 23 < 2^64) (mapped : Mapped domain 1 (t 12))
    (frame : t 10 < 2^64) (base : Mapped domain 8 (t 10))
    (tag : readLE a 1 (t 12) = header) (ptr : readLE a 8 (t 10) = work) :
    ∃ j, WeightHeader t j header work ∧ Link.AtPC text domain s (fuel+6)
      (if header < 128 then ZstdPC.block+85 else ZstdPC.block+281) j a :=
  zstd_weights.readHeader verifier_image hit live fit mapped frame base tag ptr

theorem zstdWeightFseCheck (hit : Link.AtPC text domain s fuel (ZstdPC.block+85) t a)
    (value : t 21 = rv.signed 8 header) (small : header < 128) :
    Link.AtPC text domain s (fuel+1) (if t 23 < header then ZstdPC.block+502 else ZstdPC.block+86) t a := by
  have byte : rv.signed 8 header = header := if_pos small
  apply hit.then_segment verifier_image (by decide)
  rw [← Verifier.code,zstd_weights.check,value,byte]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
