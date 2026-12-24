import RegScript.Nano.Control.RecordShape
import RegScript.Nano.Raw.Token
import RegScript.Nano.Batch.Width
import RegScript.Nano.Batch.Record
import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.LocalRecord
open ReleaseControl UlebSelect PolicyShape ProgramTokens

def body (p : RawToken.Ports m) (n : Nat) (next : Shape → Body m) : Body m :=
  if n=0 then .reject else RawToken.body p (n-1) next

private theorem shape_eq (d : Directory) (mode : Option Nat) (full : Bytes) (pc len loops : Nat) (h : UInt8) (bs : Bytes)
    (wire : (full.drop pc).take len = h::bs) :
    ((ReleaseControl.frame d mode loops h bs).map (RawToken.shape bs)) =
      geometry (source d mode full pc len loops) := by
  have fits := source_fits d mode full pc len loops
  simp only [source,wire,CompiledScan.read_eq,Scanner.frame_eq] at fits ⊢
  cases got : ReleaseControl.frame d mode loops h bs with
  | none => rfl
  | some t =>
    cases t with
    | ordinary w => cases w <;> rfl
    | special a r =>
      rw [got] at fits
      change 0<1+bs.length-r.length ∧ _ at fits
      simp only [Option.map_some,RawToken.shape,BatchWidth.shape,token,geometry]
      congr 2; omega

theorem body_eq (p : RawToken.Ports m) (program : Bytes) (pc len loops : Nat)
    (d : Directory) (mode : Option Nat) (f : Frame m)
    (next : Shape → Body m) (wire : Encoded p.bytes f ((program.drop pc).take len))
    (ready : BatchContext.Ready p.calls f d mode) :
    run (body p ((program.drop pc).take len).length next) f =
      (geometry (source d mode program pc len loops)).bind (fun t => run (next t) f) := by
  generalize viewEq : (program.drop pc).take len=segment at wire ⊢
  cases segment with
  | nil => simp [body,source,viewEq,geometry,run]
  | cons h bs =>
    rw [body,if_neg (by simp)]
    change run (RawToken.body p bs.length next) f = _
    rw [RawToken.body_eq p h bs loops _ d mode f wire ready]
    rw [← shape_eq d mode program pc len loops h bs viewEq,Option.bind_map]
    rfl

end RegScript.NanoBase.LocalRecord
