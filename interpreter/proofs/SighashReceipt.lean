import RegScript.CSighashReceipt

open RegScript RegScript.Native.SighashReceipt

private def commaBytes (bytes : Bytes) := String.intercalate ", " (bytes.map toString)

def main : IO Unit := do
  let fields := (prefixBytes 0).map toString
  IO.println ("#define SIGHASH_PROGRAM_PREFIX(flag) " ++ String.intercalate ", " (fields.set 1 "(flag)"))
  IO.println s!"static const uint8_t control[] = \{{commaBytes (0xe9 :: siblings)}};"
  IO.println s!"#define SIGHASH_SPENT {spent}u"
  IO.println s!"#define SIGHASH_REMAINING {remaining}u"
