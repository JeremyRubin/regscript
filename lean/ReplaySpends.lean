import RegScript.ZstdHost
import Lean.Data.Json
import RegScript.ActiveScan
import RegScript.SLHSpec
import RegScript.Schnorr

/-! Read the raw and compact Zstd one-input spends emitted by check_spends.py. -/
open Lean RegScript RegScript.Host

private def unsignedField (bound : Nat) (j : Json) : Except String Nat := do
  let n ← j.getNat?
  if n ≥ bound then throw s!"unsigned field out of range: {n}"
  return n

private instance : FromJson UInt8 := ⟨fun j => UInt8.ofNat <$> unsignedField UInt8.size j⟩
private instance : FromJson UInt32 := ⟨fun j => UInt32.ofNat <$> unsignedField UInt32.size j⟩

private structure TxOut where
  amount : UInt64
  script : Bytes
  deriving FromJson

private structure Receipt where
  name : String
  txid : Array UInt8
  index : UInt32
  sequence : UInt32
  version : UInt32
  lockTime : UInt32
  inputAmount : UInt64
  spentScript : Bytes
  outputs : List TxOut
  witness : List Bytes
  witnessBytes : Nat
  spent : Nat
  remaining : Nat
  dispatches : Nat
  hashCalls : Nat
  hashBlocks : Nat
  sighash : Bytes
  deriving FromJson

/-- The one-input receipt has already passed authenticateWith. Expose
the path belonging to that same control block and decoded leaf. -/
private def selectedPath (e : ReleaseHost.Envelope) (witness : List Bytes) :
    Option Extensions.TxGet.AuthenticatedPath := do
  let 0xdb :: path ← witness[2]? | none
  let siblings := (List.range (path.length / 32)).map fun i => (path.drop (32*i)).take 32
  if h : e.leaf.length = 32 ∧ path.length = 32 * siblings.length ∧
      (∀ x ∈ siblings, x.length = 32) ∧ siblings.length ≤ 128 then
    return ⟨⟨e.leaf.toArray, by simpa using h.1⟩,siblings,h.2.2.1,h.2.2.2⟩
  else none

private def check (r : Receipt) : IO Unit := do
  let fail (msg : String) := IO.userError s!"{r.name}: {msg}"
  if h : r.txid.size = 32 then
    let input := Host.Input.mk ⟨r.txid, h⟩ r.index ⟨r.inputAmount, r.spentScript⟩ r.sequence
    let tx : Host.Tx := ⟨r.version, r.lockTime, [input], r.outputs.map fun o => ⟨o.amount, o.script⟩⟩
    let some envelope := ReleaseHost.authenticateWith ZstdHost.decode input.spent r.witness
      | throw (fail "invalid leaf commitment, control block or contribution header")
    unless envelope.physical == r.witnessBytes do throw (fail "serialized witness size differs")
    unless ReleaseHost.scan envelope.program == some false do
      throw (fail "signed program must reach execution without a SUCCESS marker")
    let cu := Compute.reservation [.register envelope.physical envelope.declared]
    unless cu ≤ Compute.blockLimit && 4*cu == r.spent+r.remaining do
      throw (fail "transaction reservation differs from the execution receipt")
    let some path := selectedPath envelope r.witness | throw (fail "missing authenticated path")
    let some state := ReleaseHost.execute tx 0 envelope (fun _ => some path) (4*cu)
      | throw (fail "execution rejected the signed witness")
    unless state.remaining == r.remaining && state.dispatched == r.dispatches &&
        state.hashCalls == r.hashCalls && state.hashBlocks == r.hashBlocks do
      throw (fail s!"unexpected receipt (remaining, dispatches, hashes, blocks): {(state.remaining, state.dispatched, state.hashCalls, state.hashBlocks)} vs {(r.remaining, r.dispatches, r.hashCalls, r.hashBlocks)}")
    let message (t : Host.Tx) :=
      Host.sighash Hash.sha256 t 0 envelope.leaf envelope.annex 0xffffffff 0
    let some msg := message tx | throw (fail "missing default sighash")
    unless msg == r.sighash do throw (fail "default BIP 341 signature digest differs")
    let some edited := message {tx with lockTime := tx.lockTime + 1}
      | throw (fail "missing edited transaction digest")
    unless edited != msg do throw (fail "changing locktime preserved the digest")
    let pureSLH := ["fips", "fips-funded", "hybrid-fips", "fips-abs-height", "fips-abs-time"].contains r.name
    if pureSLH then
      -- The default directory and optional timelock precede the two
      -- 16-byte CONST instructions for PK.seed and PK.root.
      let timelockBytes := if r.name == "fips-abs-height" then 2 else if r.name == "fips-abs-time" then 8 else 0
      let body := envelope.program.drop (1 + timelockBytes)
      let key := ((body.drop 2).take 16) ++ ((body.drop 20).take 16)
      let header := [0x24, 16] ++ key.take 16 ++ [0x25, 16] ++ key.drop 16
      unless envelope.program.head? == some 0 && body.length == 166 && body.take 36 == header &&
          SLH128s.verify key msg envelope.stream && !(SLH128s.verify key edited envelope.stream) do
        throw (fail "Pure SHA2-128s signature or embedded key differs")
    -- A scanner can accept early with a smaller receipt. Check both
    -- boundaries for every program, including compact presentations.
    let run := fun e ticks => ReleaseHost.execute tx 0 e (fun _ => some path) ticks
    unless ((run envelope r.spent).map (·.remaining)) == some 0 &&
        (run envelope (r.spent - 1)).isNone do
      throw (fail "incorrect execution budget boundary")
    if pureSLH || ["shrincs-stateful", "shrincs-stateless"].contains r.name then
      let sig := envelope.stream
      let damaged := sig.set 0 (sig[0]! ^^^ 1)
      if (run {envelope with stream := damaged} (4*cu)).isSome then
        throw (fail "accepted a changed signature randomizer")
      if (ReleaseHost.execute {tx with lockTime := tx.lockTime + 1} 0 envelope
          (fun _ => some path) (4*cu)).isSome then
        throw (fail "accepted a changed transaction")
    if ["signed-key-hash", "signed-key-hash-depth-zero"].contains r.name then
      let key := envelope.stream.take 32
      let sig := envelope.stream.drop 32
      unless VM.Schnorr.verify Hash.sha256 (.named 0) key sig msg &&
          !(VM.Schnorr.verify Hash.sha256 (.named 0) key sig edited) do
        throw (fail "BIP 340 signature differs")
    let stream :: program :: rest := r.witness | throw (fail "incomplete witness")
    if (ReleaseHost.authenticateWith ZstdHost.decode input.spent (stream :: (program ++ [0xff]) :: rest)).isSome then
      throw (fail "changed program authenticated against original output")
  else throw (fail "invalid outpoint")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let receipt ← IO.ofExcept (Json.parse line >>= fromJson?)
    check receipt
