import ExecHashChainRead

/-! The complete CHAIN header advances the program reader by four bytes.
  The seed and digit selectors are held on the stack across calls. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte source take segments p len : Nat} {xs tail : Bytes}
  {seed digit stop packed : UInt8}

theorem ChainReadCode.fields (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (active : Active domain v w pc m) (link : w 1 = address (start+114))
    (rd : w 10 = v 11) (dst : w 11 = base v+88)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (seed::digit::stop::packed::tail)) :
    ∃ n u a, Active domain v u pc a ∧ HeaderWrites v a m ∧
      readLE a 1 (base v+88) = seed.toNat ∧ readLE a 1 (base v+80) = digit.toNat ∧
      readLE a 1 (base v+120) = stop.toNat ∧ readLE a 1 (base v+104) = packed.toNat ∧
      OperandReader (v 11) p len a tail ∧ Link.AtPC text domain s n (start+130) u a := by
  have image := leaf.toImage
  obtain ⟨_, back, ok, seedSlot, rest, _, resume⟩ :=
    active.readByte leaf hit link rd dst (by decide) above separate mapped wire input
  obtain ⟨_, _, c, l, r, d, _, e⟩ :=
    back.enterByte code.secondCall image (code.firstCheck.pass image resume ok) (by decide)
  obtain ⟨_, back', ok', digitSlot, rest', _, resume'⟩ :=
    c.readByte leaf e l r d (by decide) above separate mapped wire rest
  obtain ⟨_, _, c', l', r', d', _, e'⟩ :=
    back'.enterByte code.stopCall image (code.secondCheck.pass image resume' ok') (by decide)
  obtain ⟨_, back'', ok'', stopSlot, rest'', _, resume''⟩ :=
    c'.readByte leaf e' l' r' d' (by decide) above separate mapped wire rest'
  obtain ⟨_, _, c₃, l₃, r₃, d₃, _, e₃⟩ :=
    back''.enterByte code.packedCall image (code.stopCheck.pass image resume'' ok'') (by decide)
  obtain ⟨_, last, good, field, next, _, done⟩ :=
    c₃.readByte leaf e₃ l₃ r₃ d₃ (by decide) above separate mapped wire rest''
  have := active.stack.top
  refine ⟨_, _, _, last, ?_, ?_, ?_, ?_, field, next, code.packedCheck.pass image done good⟩
  · exact (byteRAM.writes (by decide)).trans ((byteRAM.writes (by decide)).trans
      ((byteRAM.writes (by decide)).trans (byteRAM.writes (by decide))))
  · refine (read_same _ _ ?_).trans seedSlot
    intro i lo hi
    exact (byteRAM.keep (by omega) (by omega)).trans
      ((byteRAM.keep (by omega) (by omega)).trans (byteRAM.keep (by omega) (by omega)))
  · refine (read_same _ _ ?_).trans digitSlot
    intro i lo hi
    exact (byteRAM.keep (by omega) (by omega)).trans (byteRAM.keep (by omega) (by omega))
  refine (read_same _ _ ?_).trans stopSlot
  intro i lo hi
  exact byteRAM.keep (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
