import RegScript.COrdinals
import RegScript.OrdinalSpend
import RegScript.WalkerEquivalence

namespace RegScript.Walker
open Host Examples

/-- The seven-byte program and depth-one envelope used by the native
rs_verify ordinal check, evaluated from a transaction and a witness.
A successful spend has one possible stream and exactly 609 work left. -/
theorem ordinalReceipt (tx : Tx) (idx : UInt32) (input : Input) (stream : Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hc : input.spent.script = [0x52, 0x20] ++ merkleRoot Hash.sha256 (List.replicate 32 0)
      (leafHash Hash.sha256 ordinals)) :
    checkInput tx idx [stream, ordinals, COrdinals.controlBlock] =
      if stream = [0, 1] then some (.register (.normal 609)) else none := by
  rw [checkInput_eq]
  change Host.checkInput tx idx (leafWitness ordinals stream (List.replicate 32 0) none) = _
  rw [Host.ordinals_input tx idx input stream (List.replicate 32 0) none hi (by decide) hc]
  by_cases exactStream : stream = [0, 1]
  · subst stream
    decide
  · simp [exactStream]

end RegScript.Walker
