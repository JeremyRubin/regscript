import RegScript.Nano.Values.EqualRows
import RegScript.Nano.Values.EqualSource

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkEqual
open CandidateProbe OperandFrame ControlBranch

/-- Populate the second operand from just the literal's bounded interval
on the authenticated tape. Bytes outside its extent may be arbitrary. -/
theorem loadLiteral (src : Layout n m) (code : UlebSelect.BytePins n) (dst : Layout Width m)
    (f : Frame m) (off : Nat) (bytes : Bytes) (width : bytes.length≤520) (free : before src dst)
    (wire : ∀ i (inside : i<bytes.length),octet (src.get f) (code (off+i))=bytes[i]) :
    run (src.load dst (LiteralRow.pins code off bytes.length) (List.finRange Width)) f=
      some (dst.put f (BankProgram.encodeValue 520 bytes)) := by
  let shifted := fun j => code (off+j)
  have encoded : UlebSelect.Encoded shifted (src.get f) bytes := by
    intro j valid bit
    have atByte := octet_at (src.get f) (code (off+j)) bit
    rw [wire j valid] at atByte
    exact atByte.symm
  have fields := LiteralRow.pins_eq shifted (src.get f) bytes encoded 0 bytes.length width (by omega)
  rw [Layout.load_all src dst free]
  congr 2
  simpa [shifted,LiteralRow.pins] using fields

end RegScript.NanoBase.WalkEqual
