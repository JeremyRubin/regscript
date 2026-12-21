import RegScript.Nano.Base
import RegScript.CPolicyBytes

namespace RegScript.NanoBase
open VM.CPolicyBytes

/-- Select the inputs of one circuit from the two byte strings. Missing
bytes are zero through the end of the longer input. -/
def xorInputs (a b : Bytes) (byte bit : Nat) (scratch : Frame 6) : Frame 6 :=
  fun r => if r = 0 then ((a[byte]?.getD 0).toBitVec.getLsbD bit)
    else if r = 1 then ((b[byte]?.getD 0).toBitVec.getLsbD bit)
    else scratch r

/-- Every live output bit of the Base XOR context agrees with the
four-NAND circuit, including the tail of unequal-length inputs. -/
theorem xor_output_bit (a b : Bytes) (i : Nat) (bit : Fin 8) (scratch : Frame 6)
    (hi : i < (Kind.xor.output a b).length) :
    (run xorBit (xorInputs a b i bit scratch)).map (fun out => out 5) =
      ((Kind.xor.output a b)[i]?).map (fun v => v.toBitVec.getLsbD bit) := by
  rw [xorBit_result, output_byte .xor a b i hi]
  simp [xorInputs, byteAt, Kind.code]

end RegScript.NanoBase
