import RegScript.NanoVerifier
import RegScript.Concrete
import RegScript.BaseMode
import RegScript.NanoRawEvaluation

/-! Native timing driver for the executable leaf semantics. -/
open RegScript

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def hexBytes (value : String) : Option Bytes :=
  decode value.toList []
where
  decode : List Char → Bytes → Option Bytes
    | [], acc => some acc.reverse
    | hi :: lo :: rest, acc => do
      let byte := UInt8.ofNat (16 * (← hexDigit hi) + (← hexDigit lo))
      decode rest (byte :: acc)
    | _, _ => none

private structure TxCase where
  tx : Host.Tx
  witness : List Bytes
  ticks : UInt32
  expected : PooledEntry.Observation

private structure Case where
  context : VM.Context
  program : Bytes
  stream : Bytes
  budget : Nat
  declaredWitness : Option (List Bytes)
  spend : Option TxCase
  expected : Option VM.Result

private def readCase (nanoHash transaction : Bool) : IO Case := do
  let input ← IO.getStdin
  let line := fun (name : String) => do
    let s ← input.getLine
    if s.isEmpty then throw (IO.userError s!"missing {name}")
    return (s.dropEndWhile (fun c => c == '\r' || c == '\n')).toString
  let bytes := fun name => do
    let some value := hexBytes (← line name) | throw (IO.userError s!"invalid {name} hex")
    return value
  let word := fun name => do
    let some value := (← line name).toNat? | throw (IO.userError s!"invalid {name}")
    if value ≥ UInt32.size then throw (IO.userError s!"{name} exceeds uint32")
    return value.toUInt32
  let program ← bytes "program"
  let stream ← bytes "stream"
  let control ← bytes "control"
  let annex ← bytes "annex"
  let digest ← bytes "SIGHASH_DEFAULT"
  unless digest.length == 32 do throw (IO.userError "expected a 32-byte SIGHASH_DEFAULT")
  let version ← word "version"
  let lockTime ← word "lockTime"
  let sequence ← word "sequence"
  let outcome ← line "outcome"
  let remaining ← word "remaining work"
  let expected ← match outcome with
    | "normal" => pure (some (VM.Result.normal remaining.toNat))
    | "reject" => do
      unless remaining == 0 do throw (IO.userError "expected zero remaining work for rejection")
      pure none
    | _ => throw (IO.userError "expected normal or reject")
  let witness := [stream, program, control] ++ (if annex.isEmpty then [] else [annex])
  let size := Host.witnessSize witness
  let declared := control.head? == some 0xdb
  unless (declared || control.head? == some 0xe9) && control.length ≤ 4097 &&
      (control.length - 1) % 32 == 0 && (annex.isEmpty || annex.head? == some 0x50) &&
      size ≤ 4000000 do throw (IO.userError "expected a register leaf witness")
  let spend ← if transaction then do
    unless declared do throw (IO.userError "expected an authenticated 0xda input")
    let outpoint ← bytes "outpoint"
    let id := (outpoint.take 32).toArray
    let amount ← bytes "input amount"
    let script ← bytes "spent script"
    let payment ← bytes "serialized output"
    let ticks ← word "available ticks"
    let receipt : PooledEntry.Receipt := ⟨← word "spent", remaining, ← word "dispatches",
      ← word "hash calls", ← word "compression blocks"⟩
    unless outpoint.length == 36 && amount.length == 8 && payment.length ≥ 9 do
      throw (IO.userError "malformed transaction fields")
    let some (len, outputScript) := VM.readCompact (payment.drop 8)
      | throw (IO.userError "invalid output length")
    unless len == outputScript.length do throw (IO.userError "expected one output")
    let little (bs : Bytes) := VM.unsigned bs.reverse
    if h : id.size = 32 then
      let prev : Host.Input := ⟨⟨id,h⟩, (little (outpoint.drop 32)).toUInt32,
        ⟨(little amount).toUInt64, script⟩, sequence⟩
      let tx : Host.Tx := ⟨version, lockTime, [prev], [⟨(little (payment.take 8)).toUInt64, outputScript⟩]⟩
      pure (some (⟨tx, witness, ticks, ⟨expected.isSome, remaining, receipt⟩⟩ : TxCase))
    else throw (IO.userError "invalid outpoint")
    else pure none
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected input after fixture")
  let sha := if nanoHash then NanoBase.sha256 else Hash.sha256
  let context : VM.Context := {
    sha256 := sha, sha1 := Host.crypto.sha1, ripemd160 := Host.crypto.ripemd160
    schnorr := VM.Schnorr.verify sha, version := version.toNat, lockTime, sequence
    sighash := fun site flag => if site == 0xffffffff && flag == 0 then some digest else none }
  return { context, program, stream, budget := Host.workBudget size
           declaredWitness := if declared then some witness else none, spend, expected }

private def runOnce (verify : Host.Tx → UInt32 → List Bytes → UInt32 → PooledEntry.Observation)
    (input : IO.Ref Case) : IO Unit := do
  -- Fetch the operands inside each iteration so the native compiler cannot
  -- hoist the pure scanner or evaluator out of the measurement loop.
  let c ← input.get
  if let some spend := c.spend then
    let result := verify spend.tx 0 spend.witness spend.ticks
    unless result == spend.expected do
      throw (IO.userError s!"expected {repr spend.expected}, got {repr result}")
    return
  let result := match c.declaredWitness with
    | none => VM.evalLeaf c.context c.program c.stream c.budget
    | some witness =>
      let host : ReleaseMachine.Host := {
        context := c.context, schnorr := fun d k s m => some (c.context.schnorr d k s m)
        mainSize := 0, siteAt := fun _ _ => none }
      let (receipt, ok) := CSource.ReleasePublic.standalone CSource.ReleasePublic.budget
        ReleaseInterpreter.run host (fun _ _ _ => true) true witness
      if ok then some (.normal receipt.remaining.toNat) else none
  unless result == c.expected do
    throw (IO.userError s!"expected {repr c.expected}, got {repr result}")

def main (args : List String) : IO Unit := do
  let single := args.getLast? == some "--single-pass"
  let options := if single then args.dropLast else args
  let (count, nanoHash, transaction, verify) ← match options with
    | [count] => pure (count, false, false, BaseMode.verify)
    | [count, "--transaction"] => pure (count, false, true, BaseMode.verify)
    | [count, "--transaction", "--nano-hash"] => pure (count, true, true, BaseMode.verifyNanoHash)
    | [count, "--transaction", "--nano"] => pure (count, true, true, NanoBase.verify)
    | [count, "--transaction", "--nano-raw"] => pure (count, true, true, NanoBase.RawSpend.verify)
    | [count, "--transaction", "--nano-frame"] => pure (count, true, true, BaseMode.verifyNanoFrame)
    | _ => throw (IO.userError "usage: regscript_bench ITERATIONS [--transaction [--nano|--nano-raw|--nano-hash|--nano-frame]] [--single-pass]")
  let some n := count.toNat? | throw (IO.userError "expected a positive iteration count")
  if n == 0 || n ≥ UInt32.size then throw (IO.userError "iteration count must fit a positive uint32")
  if single && n != 1 then throw (IO.userError "single pass requires one iteration")
  let input ← IO.mkRef (← readCase nanoHash transaction)
  unless single do runOnce verify input
  let start ← IO.monoNanosNow
  for _ in [:n] do runOnce verify input
  let stop ← IO.monoNanosNow
  IO.println (stop - start)
