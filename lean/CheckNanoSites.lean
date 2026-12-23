import RegScript.Nano.Directory.Spans
import RegScript.ReleaseDefinitions
import RegScript.Base

open RegScript RegScript.NanoBase

private def record : ReleaseControl.Effects (List Nat) where
  debit _ s := some s
  dispatch := id
  source _ _ _ := none
  write _ _ _ := none
  peek _ _ _ := none
  bank _ _ _ _ _ _ := none
  ordinary _ pc h args s := do
    guard (h == 0xd0)
    let [operand] := args | none
    return s ++ [VM.codePosition pc operand]

def main : IO Unit := do
  let op : Bytes := [0xd0,0x40]
  let call := fun (id : UInt8) => [0xb0,0x3f,id]
  let program : Bytes := [0,3,2,0,2] ++ op ++ op ++ call 0 ++ call 1 ++ call 2 ++
    [0x50,1,2] ++ op ++ [0xd0,0]
  let wire := program.map UInt8.toFin
  let some (p,_) := DirectorySpans.parse wire | throw (IO.userError "directory")
  unless (p.materialize wire).starts == (9,[5,5,7]) do
    throw (IO.userError "routine alias or main offset")
  let actual := ReleaseControl.run record (fun _ => true) program []
  unless actual == some [5,5,7,21,21,0xffffffff] do
    throw (IO.userError s!"unexpected SIGHASH positions {actual}")
  IO.println "Directory spans and executed positions agree for aliases, calls and repeats"
