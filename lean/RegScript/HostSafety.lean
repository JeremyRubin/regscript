import RegScript.HostSigned
import RegScript.MiniscriptSafety

namespace RegScript.Host
open Proof

/-- Instantiate the leaf certificate with the concrete P2MR transaction digest
and budget. On this authenticated path the complete input validator returns
the certified result for every stream whose serialized witness fits. -/
theorem signedInput_standardMiniscriptSafety (tx : Tx) (idx : UInt32) (input : Input)
    (h : Vector UInt8 20) (siblings : Bytes) (payload : Option Bytes)
    (honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings ≠ [] ∧ siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52, 0x20] ++ merkleRoot Hash.sha256 siblings
      (leafHash Hash.sha256 (encodeKeyHashSignature h.toArray.toList))) :
    let digest := h.toArray.toList
    let program := encodeKeyHashSignature digest
    let ctx := leafContext tx input idx program payload
    let witness := fun w => leafWitness program w siblings payload
    let funds := fun w => 571 + witnessSize (witness w)
    KeyHashAvailability ctx digest honest availableAfter →
      StandardMiniscriptSafety .schnorr ctx program funds (keyHashPolicy ctx digest)
        honest availableAfter 96 91 ∧
      ∀ w, checkInput tx idx (witness w) =
        if witnessSize (witness w) ≤ 4000000 then
          (VM.evalLeaf ctx program w (funds w)).map Result.register
        else none := by
  dsimp only
  intro access
  constructor
  · apply keyHash_standardMiniscriptSafety _ h _ honest availableAfter _ access
    intro w
    omega
  · intro w
    exact checkInput_eq_leaf tx idx input (encodeKeyHashSignature h.toArray.toList) w siblings payload hi hd hc

end RegScript.Host
