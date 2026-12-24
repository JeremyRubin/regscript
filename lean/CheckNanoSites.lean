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
  move _ _ _ := none
  bank _ _ _ _ _ _ := none
  restore _ _ result := result
  ordinary _ pc h args s := do
    guard (h == 0xd0)
    let [operand] := args | none
    return s ++ [VM.codePosition pc operand]

def main : IO Unit := do
  let op : Bytes := [0xd0,0x40]
  -- f1 aliases f0. The body of f2 calls f1 and then hashes at its own
  -- offset. Main exercises CLOBBER, RESTORE, BATCH and a repeated site.
  let program : Bytes := [24,32,0,64] ++ op ++ [0x5c,1] ++ op ++
    [0x5c,0,0x5e,1,0x5d,2,0xff,0x50,1,2] ++ op ++ [0xd0,0]
  let wire := program.map UInt8.toFin
  let some (p,_) := DirectorySpans.parse wire | throw (IO.userError "directory")
  unless (p.materialize wire).starts == (10,[4,4,6]) do
    throw (IO.userError "routine alias or main offset")
  let actual := ReleaseControl.run record (fun _ => true) program []
  unless actual == some [4,4,4,8,20,20,0xffffffff] do
    throw (IO.userError s!"unexpected SIGHASH positions {actual}")
  IO.println "Directory spans and executed positions agree for aliases, calls and repeats"
