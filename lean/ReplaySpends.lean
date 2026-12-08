import Lean.Data.Json
import RegScript.Concrete
import RegScript.Encoding

/-! Read the one-input, one-output transactions emitted by check_spends.py. -/
open Lean RegScript RegScript.Host

private def unsignedField (bound : Nat) (j : Json) : Except String Nat := do
  let n ← j.getNat?
  if n ≥ bound then throw s!"unsigned field out of range: {n}"
  return n

private instance : FromJson UInt8 := ⟨fun j => UInt8.ofNat <$> unsignedField UInt8.size j⟩
private instance : FromJson UInt32 := ⟨fun j => UInt32.ofNat <$> unsignedField UInt32.size j⟩

private structure Receipt where
  name : String
  txid : Array UInt8
  index : UInt32
  sequence : UInt32
  version : UInt32
  lockTime : UInt32
  inputAmount : UInt64
  spentScript : Bytes
  outputAmount : UInt64
  outputScript : Bytes
  witness : List Bytes
  witnessBytes : Nat
  remaining : Nat
  deriving FromJson

private def check (r : Receipt) : IO Unit := do
  if h : r.txid.size = 32 then
    let input := Host.Input.mk ⟨r.txid, h⟩ r.index ⟨r.inputAmount, r.spentScript⟩ r.sequence
    let tx := Host.Tx.mk r.version r.lockTime [input] [⟨r.outputAmount, r.outputScript⟩]
    unless witnessSize r.witness == r.witnessBytes do
      throw <| IO.userError s!"{r.name}: serialized witness size differs"
    if r.name == "signed-key-hash" then
      let stream :: program :: _ := r.witness
        | throw <| IO.userError s!"{r.name}: missing stream or program"
      let digest := Hash.ripemd160 (Hash.sha256 (stream.take 32))
      unless program == encodeKeyHashSignature digest do
        throw <| IO.userError s!"{r.name}: program differs from the certified template"
    let actual := checkInput tx 0 r.witness
    unless actual == some (.register (.normal r.remaining)) do
      throw <| IO.userError s!"{r.name}: expected {r.remaining} remaining work, got {repr actual}"
  else throw <| IO.userError s!"{r.name}: invalid outpoint"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let receipt ← IO.ofExcept (Json.parse line >>= fromJson?)
    check receipt
