import RegScript.ReleaseSliceFields
import RegScript.CSourceReaderCore

namespace RegScript.CSource.SliceFields
open ReleaseSliceFields

/-- Borrow exactly the fields following the SLICE opcode. The long
forms retain the policy byte at the front of the execution operands. -/
def scan (form : Form) (pre memory : List UInt8) (r : Reader) : Option Wire.Frame := do
  let next ← Reader.take? (size form) r
  let args := (r.unread memory).take (size form)
  let _ ← decode form args
  return .op (pre ++ args) (next.unread memory)

theorem scan_eq (form : Form) (pre : List UInt8) {memory : List UInt8} {sizeMax : Nat}
    {r : Reader} (live : r.Live memory sizeMax) :
    scan form pre memory r = ReleaseSliceFields.frame form pre (r.unread memory) := by
  rw [ReleaseSliceFields.scan_eq]
  simp only [scan,Reader.take?,Reader.take_eq,Reader.unread_length live]
  split
  · cases decode form ((r.unread memory).take (size form)) <;>
      simp [Reader.unread_skip]
  · rfl

end RegScript.CSource.SliceFields
