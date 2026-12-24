import RegScript.Nano.Program.Tokens
import RegScript.Nano.Program.PolicyShape

namespace RegScript.NanoBase
open ProgramTokens PolicyShape

namespace LocalRecord

def geometry : Token → Option Shape
  | .invalid => none | .marker => some .marker | .atom w _ => some (.atom w)
  | .loop _ s => some (.loop s) | .branch _ h y no => some (.branch h y no)

end LocalRecord

namespace RecordPorts

def bits (n : Nat) := n.log2+3
abbrev row (n : Nat) := 4*bits n

def field : Option Shape → Fin 4 → Nat
  | none,_ => 0
  | some .marker,r => if r=0 then 1 else 0
  | some (.atom w),r => if r=0 then 2 else if r=1 then w else 0
  | some (.loop s),r => if r=0 then 3 else if r=1 then s else 0
  | some (.branch h y no),r => if r=0 then 4 else if r=1 then h else if r=2 then y else no

def encode (n : Nat) (s : Option Shape) : Frame (row n) := Compile.pack fun r i => (field s r).testBit i.val

end RecordPorts

end RegScript.NanoBase
