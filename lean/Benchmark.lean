import RegScript.Concrete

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

private structure Case where
  context : VM.Context
  program : Bytes
  stream : Bytes
  budget : Nat
  expected : Option VM.Result

private def readCase : IO Case := do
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
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected input after fixture")
  let expected ← match outcome with
    | "normal" => pure (some (VM.Result.normal remaining.toNat))
    | "reject" => do
      unless remaining == 0 do throw (IO.userError "expected zero remaining work for rejection")
      pure none
    | _ => throw (IO.userError "expected normal or reject")
  let witness := [stream, program, control] ++ (if annex.isEmpty then [] else [annex])
  let size := Host.witnessSize witness
  unless control.head? == some 0xe9 && control.length ≥ 33 && control.length ≤ 4097 &&
      (control.length - 1) % 32 == 0 && (annex.isEmpty || annex.head? == some 0x50) &&
      size ≤ 4000000 do throw (IO.userError "expected a positive-depth register leaf witness")
  let context : VM.Context := {
    sha256 := Host.crypto.sha256, sha1 := Host.crypto.sha1, ripemd160 := Host.crypto.ripemd160
    schnorr := Host.crypto.schnorr, version := version.toNat, lockTime, sequence
    sighash := fun site flag => if site == 0xffffffff && flag == 0 then some digest else none }
  return { context, program, stream, budget := 571 + size, expected }

private def runOnce (input : IO.Ref Case) : IO Unit := do
  -- Fetch the operands inside each iteration so the native compiler cannot
  -- hoist the pure scanner or evaluator out of the measurement loop.
  let c ← input.get
  let result := VM.evalLeaf c.context c.program c.stream c.budget
  unless result == c.expected do
    throw (IO.userError s!"expected {repr c.expected}, got {repr result}")

def main (args : List String) : IO Unit := do
  let [count] := args | throw (IO.userError "usage: regscript_bench ITERATIONS")
  let some n := count.toNat? | throw (IO.userError "expected a positive iteration count")
  if n == 0 || n ≥ UInt32.size then throw (IO.userError "iteration count must fit a positive uint32")
  let input ← IO.mkRef (← readCase)
  runOnce input
  let start ← IO.monoNanosNow
  for _ in [:n] do runOnce input
  let stop ← IO.monoNanosNow
  IO.println (stop - start)
