import RegScript.CLiteralReceipt

open RegScript RegScript.Native.LiteralReceipt

private def commaBytes (bytes : Bytes) := String.intercalate ", " (bytes.map toString)

/-- Keep the symbolic literals as C parameters and emit the bytes fixed by the theorem. -/
def main : IO Unit := do
  IO.println s!"#define LITERAL_PROGRAM(x, y) \{{commaBytes prefixBytes}, (x), (y)}"
  IO.println s!"static const uint8_t control[] = \{{commaBytes (0xe9 :: siblings)}};"
