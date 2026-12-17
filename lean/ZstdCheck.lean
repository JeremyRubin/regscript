import RegScript.ZstdDecode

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

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result := (item line).bind (RegScript.Zstd.decode · 4000000)
    IO.println ((result.map encodeHex).getD "-")
