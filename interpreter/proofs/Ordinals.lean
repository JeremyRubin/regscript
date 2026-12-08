import RegScript.COrdinals

open RegScript RegScript.Examples RegScript.COrdinals

private def cArray (name : String) (bytes : Bytes) : String :=
  let values := String.intercalate ", " (bytes.map (toString ·.toNat))
  "static const uint8_t " ++ name ++ "[] = {" ++ values ++ "};"

/-- Emit the concrete data used on both sides of `COrdinals.expected`. -/
def main : IO Unit := do
  IO.println (cArray "program" ordinals)
  IO.println (cArray "control" controlBlock)
  IO.println (cArray "accepted_stream" acceptedStream)
  IO.println s!"static const uint32_t expected_spent = {spent};"
  IO.println s!"static const uint32_t expected_remaining = {remaining};"
