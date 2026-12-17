import RegScript.AncestorSighash
import RegScript.NanoVerifier
import Lean.Data.Json
import RegScript.BaseMode
import RegScript.NanoRawEvaluation

/-! JSON-lines interface for an already funded transaction input. -/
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

open ReleaseControl (FrameReader frame scan) in
/-- In the preceding dialect the new instruction was a SUCCESS marker.
Use the structural reader so a literal or an immediate cannot select it. -/
private def usesAncestor (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) : Bool :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let envelope ← ReleaseHost.authenticate input.spent witness
    let (d, _) ← ReleaseDirectory.parse envelope.program
    let found (definition : Bool) (wire : Bytes) :=
      let probe : FrameReader := fun dir _ loops h tail =>
        if AncestorSighash.selected h tail then some (.ordinary .success)
        else match frame dir definition loops h tail with
        | some (.ordinary .success) => none
        | other => other
      match scan d false wire probe with
      | .success => true
      | _ => false
    return d.routines.any (found true) || found false d.main).getD false

private def verify (run : Host.Tx → UInt32 → List Bytes → UInt32 → PooledEntry.Observation)
    (historical : Bool) (j : Json) : Except String Json := do
  let items (key : String) := do return (← (← j.getObjVal? key).getArr?).toList
  let tx : Host.Tx := ⟨← u32 j "version", ← u32 j "lockTime",
    ← (← items "inputs").mapM input, ← (← items "outputs").mapM output⟩
  let idx ← u32 j "inputIndex"
  let witness ← (← items "witness").mapM bytes
  let result := run tx idx witness (← u32 j "ticks")
  -- The previous scan could only reject the definition or finish main
  -- before dispatch. Ordinary successful replays need no second scan.
  if historical && result.result.dispatches == 0 && usesAncestor tx idx witness then
    throw "Nano comparison modes predate SIGHASH_ANCESTOR_DEPTH_N. Run regscript_base without a mode."
  return Json.mkObj [("ok", toJson result.ok), ("balance", toJson result.balance.toNat),
    ("spent", toJson result.result.spent.toNat), ("remaining", toJson result.result.remaining.toNat),
    ("dispatches", toJson result.result.dispatches.toNat), ("hashCalls", toJson result.result.hashCalls.toNat),
    ("hashBlocks", toJson result.result.hashBlocks.toNat)]

def main (args : List String) : IO Unit := do
  let run ← match args with
    | [] => pure AncestorSighash.verify
    | ["--nano-hash"] => pure BaseMode.verifyNanoHash
    | ["--nano"] => pure NanoBase.verify
    | ["--nano-raw"] => pure NanoBase.RawSpend.verify
    | ["--nano-frame"] => pure BaseMode.verifyNanoFrame
    | _ => throw (IO.userError "usage: regscript_base [--nano|--nano-raw|--nano-hash|--nano-frame]")
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= verify run (!args.isEmpty))
    stdout.putStrLn result.compress
    stdout.flush
