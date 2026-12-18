import RegScript.ZstdABI

/-! One hex item per line. Use the maximum physical witness size to
isolate compressed-program validity from transaction admission. -/

private def item (s : String) : Option ByteArray := do
  let hex := "0123456789abcdef".toList
  let mut out := ByteArray.empty
  let mut high := none
  for c in s.trimAscii do
    let digit := hex.idxOf c.toLower
    guard (digit < 16)
    if let some v := high then
      out := out.push (16 * v + digit).toUInt8
      high := none
    else
      high := some digit
  guard high.isNone
  return out

private def encodeHex (bytes : ByteArray) : String := Id.run do
  let hex := "0123456789abcdef".toList.toArray
  let mut text := ""
  for b in bytes do
    text := (text.push hex[b.toNat / 16]!).push hex[b.toNat % 16]!
  return text

open RegScript.Zstd.Native

-- The prefix can succeed even if the payload or the schedule fails.
-- Compare it separately, and include every last_use entry on P2 success.
private def inspectBody (bytes : ByteArray) : String := Id.run do
  let 0x04 :: body := bytes.data.toList | return "0 -"
  let input := some (body.map UInt8.toBitVec)
  let some size := sizeABI input true | return "0 -"
  let plan := planABI input true true true size
  let pages := plan.map (fun xs => String.intercalate "," (xs.map toString))
  return s!"{size} {pages.getD "-"}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some bytes := item line | throw (IO.userError "invalid hex item")
    let result := RegScript.Zstd.decode bytes 4000000
    IO.println s!"{(result.map encodeHex).getD "-"} {inspectBody bytes}"
