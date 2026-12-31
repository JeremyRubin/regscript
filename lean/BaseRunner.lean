import RegScript.Resident
import RegScript.ActiveScan
import RegScript.ScheduledActivePool
import Lean.Data.Json

/-! JSON-lines interface for a funded input or transaction admission and execution. -/
open Lean RegScript

private def uint (j : Json) (key : String) (limit : Nat) : Except String Nat := do
  let n ← (← j.getObjVal? key).getNat?
  unless n < limit do throw s!"{key} out of range"
  return n

private def u32 (j : Json) (key : String) : Except String UInt32 := do
  return (← uint j key UInt32.size).toUInt32

private def bytes (j : Json) : Except String Bytes := do
  let chars := (← j.getStr?).toList
  let rec decode : List Char → Bytes → Except String Bytes
    | [], acc => pure acc.reverse
    | a :: b :: rest, acc => do
      let digit (c : Char) := "0123456789abcdef".toList.idxOf c.toLower
      let hi := digit a
      let lo := digit b
      unless hi < 16 && lo < 16 do throw "invalid hexadecimal digit"
      decode rest ((16 * hi + lo).toUInt8 :: acc)
    | [_], _ => throw "incomplete hexadecimal byte"
  decode chars []

private def output (j : Json) : Except String Host.Output := do
  return ⟨(← uint j "amount" UInt64.size).toUInt64, ← bytes (← j.getObjVal? "script")⟩

private def input (j : Json) : Except String Host.Input := do
  let txid := (← bytes (← j.getObjVal? "txid")).toArray
  if h : txid.size = 32 then
    return ⟨⟨txid,h⟩, ← u32 j "index", ← output (← j.getObjVal? "spent"), ← u32 j "sequence"⟩
  else throw "txid must contain 32 bytes in serialized outpoint order"

private def items (j : Json) (key : String) : Except String (List Json) := do
  return (← (← j.getObjVal? key).getArr?).toList

private def transaction (j : Json) (inputs : List Json) : Except String Host.Tx := do
  return ⟨← u32 j "version", ← u32 j "lockTime",
    ← inputs.mapM input, ← (← items j "outputs").mapM output⟩

private def counters (r : PooledEntry.Receipt) : List (String × Json) :=
  [("spent", toJson r.spent.toNat), ("remaining", toJson r.remaining.toNat),
   ("dispatches", toJson r.dispatches.toNat), ("hashCalls", toJson r.hashCalls.toNat),
   ("hashBlocks", toJson r.hashBlocks.toNat)]

private def scan (j : Json) : Except String Json := do
  let program ← bytes (← j.getObjVal? "program")
  return toJson <| match ReleaseHost.scan program with
    | none => "invalid"
    | some true => "success-marker"
    | some false => "complete"

private def verify (run : Resident.Verify) (reader : ReleaseControl.FrameReader) (j : Json) : Except String Json := do
  let tx ← transaction j (← items j "inputs")
  let idx ← u32 j "inputIndex"
  let witness ← (← items j "witness").mapM bytes
  let result := run tx idx witness (Scheduled.singlePaths tx idx witness) (← u32 j "ticks")
  -- Report the selected verifier's scan, even when its grammar differs
  -- from the current public scan. A failed spend has no success reason.
  let marker ← if result.ok then do
      let some input := tx.inputs[idx.toNat]? | throw "accepted a missing input"
      let some routed := ReleaseTransport.authenticate ZstdTransport.decode input.spent witness
        | throw "accepted an unauthenticated program"
      let some marker := ReleaseHost.scanUsing reader routed.envelope.program
        | throw "accepted malformed bytecode"
      pure marker
    else pure false
  return Json.mkObj (("ok", toJson result.ok) :: ("successMarker", toJson marker) ::
    ("balance", toJson result.balance.toNat) :: counters result.result)

/-- Classification is an explicit host assertion. An absent witness
field differs from an empty serialized stack on a sibling input. -/
private def presentation (j : Json) : Except String ReleasePool.Input := do
  let register ← (← j.getObjVal? "regscript").getBool?
  let stack ← j.getObjVal? "witness"
  if !register && stack == Json.null then return .other none
  let witness ← (← stack.getArr?).toList.mapM bytes
  return if register then .register witness else .other (some witness)

private def verifyTransaction (j : Json) : Except String Json := do
  let inputs ← items j "inputs"
  let tx ← transaction j inputs
  let block ← (← j.getObjVal? "blockRemaining").getNat?
  let some result := Scheduled.activeTransaction tx (← inputs.mapM presentation) block
    | return Json.mkObj [("ok", toJson false)]
  return Json.mkObj [("ok", toJson true), ("blockRemaining", toJson result.blockRemaining),
    ("receipts", toJson (result.receipts.map (Json.mkObj ∘ counters)))]

def main (args : List String) : IO Unit := do
  let run ← match args with
    | [] => pure (verify Scheduled.active Extensions.reader)
    | ["--scan"] => pure scan
    | ["--base"] => pure (verify Resident.base Extensions.reader)
    | ["--transaction"] => pure verifyTransaction
    | ["--nano-hash"] => pure (verify Resident.nanoHash Extensions.reader)
    | ["--nano"] => pure (verify Resident.nano NanoBase.ActiveScan.reader)
    | ["--nano-raw"] => pure (verify Resident.rawOnly ReleaseControl.frame)
    | ["--nano-frame"] => pure (verify Resident.nanoFrame NanoBase.ActiveScan.reader)
    | _ => throw (IO.userError "usage: regscript_base [--scan|--base|--transaction|--nano|--nano-raw|--nano-hash|--nano-frame]")
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= run)
    stdout.putStrLn result.compress
    stdout.flush
