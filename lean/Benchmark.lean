import RegScript.Resident
import RegScript.Concrete
import RegScript.ActiveScan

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
  paths : ReleaseHost.Paths tx
  witness : List Bytes
  ticks : UInt32
  expected : PooledEntry.Observation

private structure Case where
  context : VM.Context
  program : Bytes
  witness : List Bytes
  spend : Option TxCase
  expected : Option UInt32

private def readCase (transaction : Bool) : IO Case := do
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
    | "normal" | "success" => do
      -- Check before timing. Empty MAIN and early SUCCESS can have identical receipts.
      let marker := some (outcome == "success")
      unless ReleaseHost.scan program == marker do
        throw (IO.userError "public structural SUCCESS differs from the fixture")
      pure (some remaining)
    | "reject" => do
      unless remaining == 0 do throw (IO.userError "expected zero remaining work for rejection")
      pure none
    | _ => throw (IO.userError "expected normal, success or reject")
  let witness := [stream, program, control] ++ (if annex.isEmpty then [] else [annex])
  let size := Host.witnessSize witness
  unless control.head? == some 0xdb && control.length ≤ 4097 &&
      (control.length - 1) % 32 == 0 && (annex.isEmpty || annex.head? == some 0x50) &&
      size ≤ 4000000 do throw (IO.userError "expected a register leaf witness")
  let spend ← if transaction then do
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
      -- The fixture has one input. Build the authenticated path service
      -- outside the timed loop, including the missing-path rejection case.
      let selected := (ReleaseHost.authenticateWith ZstdHost.decode prev.spent witness).bind
        fun e => ReleaseHost.selectedPath e witness
      pure (some (⟨tx, fun _ => selected, witness, ticks, ⟨expected.isSome, remaining, receipt⟩⟩ : TxCase))
    else throw (IO.userError "invalid outpoint")
    else pure none
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected input after fixture")
  let sha := Hash.sha256
  let context : VM.Context := {
    sha256 := sha, sha1 := Host.crypto.sha1, ripemd160 := Host.crypto.ripemd160
    schnorr := VM.Schnorr.verify sha, version := version.toNat, lockTime, sequence
    sighash := fun site flag => if site == 0xffffffff && flag == 0 then some digest else none }
  return { context, program, witness, spend, expected }

/-- The standalone C fixture has no transaction callback. Contextual
instructions fail only on execution. The active reader still frames them
in skipped arms and identifies unassigned selectors during preflight. -/
private def standaloneOp (op : Extensions.Opcode) (host : ReleaseMachine.Host)
    (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit :=
  match op with
  | .txGet | .loadPath => failure
  | .trim => Extensions.Trim.trim ord
  | .stream => Extensions.StreamingSha.stream dst ord
  | .join => Extensions.StreamingSha.join dst ord
  | .chain => Extensions.chain host ord dst
  | .tapBranch => do
    let _ ← ReleaseMachine.codeByte
    let node ← ReleaseMachine.source ord (← ReleaseMachine.codeByte)
    let id ← Extensions.region
    let count ← ReleaseWords.readNumber (ReleaseMachine.effects ord)
    if valid : dst < 15 then Extensions.TapPath.tapBranch ⟨dst, valid⟩ node id count.toNat
    else failure
  | .initial => do
    let tag ← ReleaseMachine.codeByte
    ReleaseMachine.write dst (← liftM Extensions.initialStates[tag.toNat - 0x38]?)

private theorem standaloneOp_eq (op : Extensions.Opcode) (host : ReleaseMachine.Host)
    (ord : Option Nat) (dst : Nat) (ctx : Extensions.TxGet.Context) :
    standaloneOp op host ord dst =
      if op = .txGet ∨ op = .loadPath then failure else op.perform ctx host ord dst := by
  cases op <;> rfl

private def standaloneEffects (host : ReleaseMachine.Host) : ReleaseControl.Effects ReleaseMachine.State :=
  {ReleaseInterpreter.effects host with
    ordinary := fun ords offset header args =>
      match Extensions.opcode header args with
      | some op =>
        match op.operands args with
        | some fields => ReleaseMachine.framed (standaloneOp op host ords.head? (header.toNat % 16)) fields
        | none => fun _ => none
      | none =>
        match Extensions.Packing.operands header args with
        | some (h, fields) => ReleaseMachine.ordinary host ords offset h fields
        | none => fun _ => none}

private def runOnce (verify : Resident.Verify)
    (input : IO.Ref Case) : IO Unit := do
  -- Fetch the operands inside each iteration so the native compiler cannot
  -- hoist the pure scanner or evaluator out of the measurement loop.
  let c ← input.get
  if let some spend := c.spend then
    let result := verify spend.tx 0 spend.witness spend.paths spend.ticks
    unless result == spend.expected do
      throw (IO.userError s!"expected {repr spend.expected}, got {repr result}")
    return
  let host : ReleaseMachine.Host := {
    context := c.context, schnorr := fun d k s m => some (c.context.schnorr d k s m)
    program := c.program }
  let (receipt, ok) := CSource.ReleasePublic.standalone CSource.ReleasePublic.budget
    (ReleaseInterpreter.runWithEffects standaloneEffects Extensions.reader)
    host (fun _ _ _ => true) true c.witness
  let result := if ok then some receipt.remaining else none
  unless result == c.expected do
    throw (IO.userError s!"expected {repr c.expected}, got {repr result}")

def main (args : List String) : IO Unit := do
  let single := args.getLast? == some "--single-pass"
  let options := if single then args.dropLast else args
  let (count, transaction, verify) ← match options with
    | [count] => pure (count, false, Resident.base)
    | [count, "--transaction"] => pure (count, true, Resident.base)
    | [count, "--transaction", "--nano-hash"] => pure (count, true, Resident.nanoHash)
    | [count, "--transaction", "--nano"] => pure (count, true, Resident.nano)
    | [count, "--transaction", "--nano-packed"] => pure (count, true, Resident.packed)
    | [count, "--transaction", "--nano-raw"] => pure (count, true, Resident.scalar)
    | [count, "--transaction", "--nano-frame"] => pure (count, true, Resident.nanoFrame)
    | _ => throw (IO.userError "usage: regscript_bench ITERATIONS [--transaction [--nano|--nano-packed|--nano-raw|--nano-hash|--nano-frame]] [--single-pass]")
  let some n := count.toNat? | throw (IO.userError "expected a positive iteration count")
  if n == 0 || n ≥ UInt32.size then throw (IO.userError "iteration count must fit a positive uint32")
  if single && n != 1 then throw (IO.userError "single pass requires one iteration")
  let input ← IO.mkRef (← readCase transaction)
  unless single do runOnce verify input
  let start ← IO.monoNanosNow
  for _ in [:n] do runOnce verify input
  let stop ← IO.monoNanosNow
  IO.println (stop - start)
