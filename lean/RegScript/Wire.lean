import RegScript.Common

namespace RegScript.Wire

/-- Ordinary instructions retain their absolute header offset for SIGSITE and
their exact operand bytes for execution. Control bodies share their caller's VM. -/
inductive Instr where
  | op (offset : Nat) (header : UInt8) (args : Bytes)
  | branch (condition : UInt8) (yes no : List Instr)
  | loop (count : UInt8) (length : Nat) (body : List Instr)
  deriving Repr, Inhabited

inductive ScanResult where
  | malformed
  | success
  | program (code : List Instr)
  deriving Repr, Inhabited

/-- Lengths of operands and code ranges are bounded by their enclosing range,
including both branches of IF before scanning the first one. -/
def span (n : Nat) (wire : Bytes) : Option (Bytes × Bytes) :=
  let head := wire.take n
  if head.length = n then some (head, wire.drop n) else none

theorem span_append (field rest : Bytes) (n : Nat) (h : field.length = n) :
    span n (field ++ rest) = some (field, rest) := by
  subst n
  simp [span]

private def compactWidth (value : Nat) : Nat :=
  if value < 253 then 1 else if value < 65536 then 3
  else if value < 4294967296 then 5 else 9

/-- A frame describes the byte ranges that the scanner must examine next. -/
inductive Frame where
  | success
  | op (args rest : Bytes)
  | loop (count : UInt8) (body rest : Bytes)
  | branch (condition : UInt8) (headerBytes : Nat) (yes no rest : Bytes)
  deriving Inhabited

def fixed (n : Nat) (wire : Bytes) : Option Frame := do
  let (args, rest) ← span n wire
  return .op args rest

def vector (prefixBytes : Nat) (wire : Bytes) : Option Frame := do
  let some count := wire[prefixBytes]? | none
  fixed (prefixBytes + 1 + count.toNat) wire

def policyFrame (header : UInt8) (wire : Bytes) : Option Frame := do
  let kind :: args := wire | none
  let k := kind.toNat
  if k = 0x10 || k = 0x21 || k = 0x22 || k ≥ 0x2a then return .success
  if header != 0xb0 && ((0x11 ≤ k && k ≤ 0x14) || k = 0x19 ||
      (0x1b ≤ k && k ≤ 0x1f) || k = 0x23) then return .success
  match k with
  | 0x00 =>
    let (n, _) ← VM.readCompact args
    fixed (1 + compactWidth n + n) wire
  | 0x14 =>
    let cond :: sizes := args | none
    let (t, sizes) ← VM.readCompact sizes
    let (f, bodies) ← VM.readCompact sizes
    let (yes, rest) ← span t bodies
    let (no, rest) ← span f rest
    return .branch cond (3 + compactWidth t + compactWidth f) yes no rest
  | 0x23 =>
    let width :: descriptor := args | none
    if width != 0 then fixed (2 + 6 * width.toNat) wire
    else
      let (id, _) ← VM.readCompact descriptor
      if id > 1 then return .success
      fixed (2 + compactWidth id) wire
  | 0x1b => fixed (if args.head? == some 0xfe then 3 else 2) wire
  | 0x01 | 0x16 | 0x1a => fixed 1 wire
  | 0x02 | 0x04 | 0x05 | 0x06 | 0x07 | 0x08 | 0x09
  | 0x25 | 0x26 | 0x27 => fixed 3 wire
  | 0x20 | 0x24 => fixed 4 wire
  | _ => fixed 2 wire

def frame (header : UInt8) (wire : Bytes) : Option Frame := do
  let family := header.toNat / 16
  match family with
  | 0 | 13 => fixed 1 wire
  | 1 => vector 1 wire
  | 2 | 8 | 15 => return .success
  | 3 | 4 | 9 => fixed 4 wire
  | 5 =>
    if header != 0x50 then return .success
    let count :: length :: tail := wire | none
    let (body, rest) ← span length.toNat tail
    return .loop count body rest
  | 6 => vector 0 wire
  | 7 => fixed 5 wire
  | 10 => fixed 3 wire
  | 11 => policyFrame header wire
  | 12 =>
    if header = 0xcf then return .success
    let rhs :: tail := wire | none
    if rhs != 0xff then fixed 1 wire
    else
      let n :: _ := tail | none
      fixed (2 + n.toNat) wire
  | 14 => vector 4 wire
  | _ => none

/-- Each descent consumes at least the enclosing header. The initial fuel
equals the byte length and bounds every chain of recursive calls. Each nested
body is framed once, including an unselected arm or a zero-count loop. -/
def scanRange (fuel : Nat) (offset ifDepth loopDepth : Nat) (wire : Bytes)
    (rev : List Instr) : ScanResult :=
  match wire, fuel with
  | [], _ => .program rev.reverse
  | _ :: _, 0 => .malformed
  | header :: tail, fuel + 1 =>
    match frame header tail with
    | none => .malformed
    | some .success => .success
    | some (.op args rest) =>
      scanRange fuel (offset + 1 + args.length) ifDepth loopDepth rest
        (.op offset header args :: rev)
    | some (.loop count body rest) =>
      if loopDepth ≥ 4 then .malformed else
      let start := offset + 3
      match scanRange fuel start ifDepth (loopDepth + 1) body [] with
      | .malformed => .malformed
      | .success => .success
      | .program code =>
        scanRange fuel (start + body.length) ifDepth loopDepth rest
          (.loop count body.length code :: rev)
    | some (.branch cond headerBytes yes no rest) =>
      if ifDepth ≥ 32 then .malformed else
      let yesStart := offset + headerBytes
      let noStart := yesStart + yes.length
      match scanRange fuel yesStart (ifDepth + 1) loopDepth yes [] with
      | .malformed => .malformed
      | .success => .success
      | .program yesCode =>
        match scanRange fuel noStart (ifDepth + 1) loopDepth no [] with
        | .malformed => .malformed
        | .success => .success
        | .program noCode =>
          scanRange fuel (noStart + no.length) ifDepth loopDepth rest
            (.branch cond yesCode noCode :: rev)

def scan (wire : Bytes) : ScanResult := scanRange wire.length 0 0 0 wire []

end RegScript.Wire
