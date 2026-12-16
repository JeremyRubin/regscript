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

private def verify (run : Host.Tx → UInt32 → List Bytes → UInt32 → PooledEntry.Observation) (j : Json) : Except String Json := do
  let items (key : String) := do return (← (← j.getObjVal? key).getArr?).toList
  let tx : Host.Tx := ⟨← u32 j "version", ← u32 j "lockTime",
    ← (← items "inputs").mapM input, ← (← items "outputs").mapM output⟩
  let result := run tx (← u32 j "inputIndex")
    (← (← items "witness").mapM bytes) (← u32 j "ticks")
  return Json.mkObj [("ok", toJson result.ok), ("balance", toJson result.balance.toNat),
    ("spent", toJson result.result.spent.toNat), ("remaining", toJson result.result.remaining.toNat),
    ("dispatches", toJson result.result.dispatches.toNat), ("hashCalls", toJson result.result.hashCalls.toNat),
    ("hashBlocks", toJson result.result.hashBlocks.toNat)]

def main (args : List String) : IO Unit := do
  let run ← match args with
    | [] => pure BaseMode.verify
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
    let result ← IO.ofExcept (Json.parse line >>= verify run)
    stdout.putStrLn result.compress
    stdout.flush
