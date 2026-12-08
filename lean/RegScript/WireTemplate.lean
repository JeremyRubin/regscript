import RegScript.Wire
import RegScript.Encoding

namespace RegScript.Wire

def signedCode (digest : Bytes) : List Instr :=
  [.op 0 0xb0 [0x23, 0, 0], .op 4 0 [32], .op 6 1 [64],
   .op 8 0xb2 [0x0f, 0], .op 11 0xc2 ([0xff, 20] ++ digest),
   .op 34 0xd3 [0], .op 36 0xb4 [0x24, 0, 1, 3], .op 41 0xb0 [0x13, 4]]

/-- A byte of the symbolic digest can have any value, including a SUCCESS
header. The consensus scanner consumes all twenty bytes as literal data. -/
theorem scan_signedCode (digest : Bytes) (hlen : digest.length = 20) :
    scan (encodeKeyHashSignature digest) = .program (signedCode digest) := by
  iterate 20 (cases digest <;> first | (solve | simp at hlen) | rename_i b digest)
  cases digest with
  | nil => rfl
  | cons => simp at hlen

end RegScript.Wire
