import RegScript.CSighashReceipt

open RegScript RegScript.Native.SighashReceipt

private def commaBytes (bytes : Bytes) := String.intercalate ", " (bytes.map toString)

def main (args : List String) : IO Unit := do
  let depthOne ← match args with
    | ["0"] => pure false
    | ["1"] => pure true
    | _ => throw (IO.userError "expected control path depth 0 or 1")
  let fields := (prefixBytes 0).map toString
  IO.println ("#define SIGHASH_PROGRAM_PREFIX(flag) " ++ String.intercalate ", " (fields.set 1 "(flag)"))
  let path := if depthOne then siblings else []
  IO.println s!"static const uint8_t control[] = \{{commaBytes (0xe9 :: path)}};"
  IO.println s!"#define SIGHASH_SPENT {spent}u"
  IO.println s!"#define SIGHASH_REMAINING {remaining depthOne}u"
