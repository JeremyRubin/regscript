import Lean.Data.Json
import RegScript.NativeReceipt
import RegScript.WalkerEquivalence
import RegScript.Encoding
import RegScript.SLHWire
import RegScript.SLHSpec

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
  sighash : Bytes
  deriving FromJson

private def expectSpend (r : Receipt) (tx : Tx) (expected : Option VM.Result)
    (witness := r.witness) : IO Unit := do
  let tree := Host.checkInput tx 0 witness
  unless tree == expected do
    throw <| IO.userError s!"{r.name}: tree checker expected {repr expected}, got {repr tree}"
  let walker := Walker.checkInput tx 0 witness
  unless walker == expected do
    throw <| IO.userError s!"{r.name}: wire walker expected {repr expected}, got {repr walker}"
  let receipt := Native.verifyEnvelope (Native.authenticate tx 0) witness
  let expectedReceipt := Native.Receipt.ofLeaf (workBudget (witnessSize witness)) expected
  unless receipt == expectedReceipt do
    throw <| IO.userError s!"{r.name}: native receipt expected {repr expectedReceipt}, got {repr receipt}"

private def checkSLH (r : Receipt) (tx : Tx) : IO Unit := do
  let stream :: program :: _ := r.witness
    | throw <| IO.userError s!"{r.name}: missing SLH stream or program"
  let key := (stream.drop 64).take 32
  let signature := stream.drop 128
  unless stream.take 128 == SLH128s.opening key &&
      program == SLH.program (SLH128s.commitment key) do
    throw <| IO.userError s!"{r.name}: incorrect key opening or SLH program"
  let message (spend : Tx) :=
    Host.sighash Hash.sha256 spend 0 (leafHash Hash.sha256 program) r.witness[3]? 0xffffffff 0
  let some msg := message tx | throw <| IO.userError s!"{r.name}: no default sighash"
  unless msg == r.sighash && SLH128s.verify key msg signature do
    throw <| IO.userError s!"{r.name}: digest or Pure SHA2-128s verification differs"
  let changed := {tx with lockTime := tx.lockTime + 1}
  let some other := message changed | throw <| IO.userError s!"{r.name}: no changed sighash"
  unless other != msg && !(SLH128s.verify key other signature) do
    throw <| IO.userError s!"{r.name}: unchanged signature survived a transaction edit"
  expectSpend r changed none

private def check (r : Receipt) : IO Unit := do
  if h : r.txid.size = 32 then
    let input := Host.Input.mk ⟨r.txid, h⟩ r.index ⟨r.inputAmount, r.spentScript⟩ r.sequence
    let tx := Host.Tx.mk r.version r.lockTime [input] [⟨r.outputAmount, r.outputScript⟩]
    unless witnessSize r.witness == r.witnessBytes do
      throw <| IO.userError s!"{r.name}: serialized witness size differs"
    if r.name == "fips" || r.name == "fips-funded" then
      checkSLH r tx
    if r.name == "signed-key-hash" || r.name == "signed-key-hash-depth-zero" then
      let stream :: program :: control :: annex := r.witness
        | throw <| IO.userError s!"{r.name}: missing stream, program or control block"
      let digest := Hash.ripemd160 (Hash.sha256 (stream.take 32))
      unless program == encodeKeyHashSignature digest do
        throw <| IO.userError s!"{r.name}: program differs from the certified template"
      if r.name == "signed-key-hash-depth-zero" then
        unless control == [0xe9] do throw <| IO.userError "expected a single-leaf control block"
        expectSpend r tx none (stream.take 32 :: program :: control :: annex)
        -- A SUCCESS marker would accept this stream if the host skipped authentication.
        expectSpend r tx none (stream :: [0xff] :: control :: annex)
    expectSpend r tx (some (.normal r.remaining))
  else throw <| IO.userError s!"{r.name}: invalid outpoint"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let receipt ← IO.ofExcept (Json.parse line >>= fromJson?)
    check receipt
