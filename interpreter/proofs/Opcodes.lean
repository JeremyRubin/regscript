import RegScript.Execute

open RegScript RegScript.VM

/-! Generate reference states from the executable Lean VM. The C checker
uses the same deterministic callbacks and compares the complete logical state. -/

private structure Case where
  opcode : String
  wire : Bytes
  lockTime : UInt32 := 100
  sequence : UInt32 := 10
  deriving Inhabited

private def baseCase (name : String) (wire : Bytes) : Case :=
  { opcode := "OP_" ++ name, wire }

private def policyCase (name : String) (kind : UInt8) (args : Bytes)
    (dst : UInt8 := 4) : Case :=
  { opcode := "P_" ++ name, wire := (0xb0 + dst) :: kind :: args }

private def cases : List Case := [
  baseCase "READ" [4,2], baseCase "HASH" [0x14,4,2,1,2],
  baseCase "SLICE" [0x34,4,1,9,2], baseCase "JOIN_BITS" [0x44,1,0,4,2],
  baseCase "REPEAT" [0x50,3,3,0xb4,0x15,0x30],
  baseCase "JOIN" [0x64,2,0x80,4], baseCase "PATH" [0x74,4,1,0x82,0,0xff],
  baseCase "DIGITS" [0x94,4,1,3,4], baseCase "SUM_ABS" [0xa4,4,50,2],
  baseCase "VERIFY_EQUAL" [0xc4,0xff,2,0x23,0x81],
  baseCase "SIGHASH" [0xd4,0x81], baseCase "CHAIN" [0xe4,0,1,5,0,1,4],
  policyCase "CONST" 0 [3,4,5,6], policyCase "ARG" 1 [],
  policyCase "EQUAL" 2 [0,1], policyCase "TRUTH" 3 [4],
  policyCase "ADD" 4 [0,1], policyCase "SUB" 5 [2,1],
  policyCase "NUMEQUAL" 6 [0,1], policyCase "LT" 7 [2,0],
  policyCase "BOOLAND" 8 [0,0x20], policyCase "BOOLOR" 9 [0,0x20],
  policyCase "NOT" 10 [0x20], policyCase "SIZE" 11 [4],
  policyCase "RIPEMD160" 12 [4], policyCase "SHA1" 13 [4],
  policyCase "HASH256" 14 [4], policyCase "HASH160" 15 [4],
  policyCase "ABS_HEIGHT" 0x11 [0] 0, policyCase "REL_BLOCKS" 0x12 [1] 0,
  policyCase "VERIFY" 0x13 [0] 0,
  policyCase "IF" 0x14 [3,2,2,4,1,4,2] 0,
  policyCase "IF" 0x14 [0x20,2,2,4,1,4,2] 0,
  policyCase "MOVE" 0x15 [2], policyCase "DEPTH" 0x16 [],
  policyCase "PEEK" 0x17 [3], policyCase "TAKE" 0x18 [3] 15,
  policyCase "TOALT" 0x19 [4] 0, policyCase "FROMALT" 0x1a [] 15,
  policyCase "SIGSITE" 0x1b [4] 0, policyCase "SIGSITE" 0x1b [0xff] 0,
  policyCase "SIGSITE" 0x1b [0xfe,4] 0,
  { policyCase "ABS_TIME" 0x1c [8] 0 with lockTime := 500000001 },
  { policyCase "REL_TIME512" 0x1d [1] 0 with sequence := 0x40000a },
  policyCase "RES1" 0x1e [0xff] 0, policyCase "RES2" 0x1f [0xff] 0,
  policyCase "MUL" 0x20 [1,2,0], policyCase "LOADCURVE" 0x23 [0,0] 0,
  policyCase "BIP340SCHNORR" 0x24 [5,6,7],
  policyCase "XOR" 0x25 [4,1], policyCase "AND" 0x26 [4,1],
  policyCase "OR" 0x27 [4,1], policyCase "INVERT" 0x28 [4],
  policyCase "BYTEREV" 0x29 [4]]

private def registers : Array Bytes := #[
  [2], [3], [0x82], [1], [0x23,0x81],
  List.replicate 66 0x61, List.replicate 132 0x62, List.replicate 32 0x63,
  [0x00,0x65,0xcd,0x1d], [9], [10], [11], [12], [13], [14]]

private def initial (budget : Nat) : Machine := {
  registers := fun r => registers[r.val]!
  stream := [3,0x41,0x42,0x43], stack := [[0x31], [0x41]], alt := [[0x55]], work := budget }

private def digest (size : Nat) (tag : UInt8) (bs : Bytes) : Bytes :=
  let seed := bs.foldl (fun x b => x * 17 + b) tag
  (List.range size).map (fun i => seed + i.toUInt8)

private def context (c : Case) : Context := {
  sha256 := digest 32 1, sha1 := digest 20 2, ripemd160 := digest 20 3,
  schnorr := fun dom pk sig msg => dom == .named 1 && pk == registers[5]! &&
    sig == registers[6]! && msg == registers[7]!,
  sighash := fun site flag => some (digest 32 flag (bigEndian site 4)),
  version := 2, lockTime := c.lockTime, sequence := c.sequence }

private def cList (xs : List String) := "{" ++ String.intercalate "," xs ++ "}"
private def cSpan (bs : Bytes) :=
  if bs.isEmpty then "{NULL,0}" else
    "{(const uint8_t[])" ++ cList (bs.map (toString ·.toNat)) ++ "," ++ toString bs.length ++ "}"

private def cStack (stack : List Bytes) :=
  cList [toString stack.length, if stack.isEmpty then "{{NULL,0}}" else cList (stack.map cSpan)]

private def cState (st : Machine) : String :=
  let values := (List.finRange 15).map (fun r => cSpan (st.registers r))
  let (id, width, desc) := match st.curve with
    | .named i => (Int.ofNat i.val, if i.val = 0 then 32 else 66, [])
    | .explicit w fields => (-1, w, (UInt8.ofNat w :: fields))
  cList [cList values, cSpan st.stream, cStack st.stack, cStack st.alt,
    toString st.work, toString st.site ++ "u", cList [toString id, toString width, cSpan desc]]

private def runCase (c : Case) (budget : Nat) : Option Machine := do
  let .program code := Wire.scan c.wire | none
  execCode (context c) (.start c.wire code) code (initial budget)

private def dumpCase (i : Nat) (c : Case) (mode : String) : IO Unit := do
  let some funded := runCase c 4096 | throw (IO.userError s!"no successful path for {c.opcode}")
  let cost := 4096 - funded.work
  if mode == "roster" then
    IO.println s!"{i} {c.opcode} {c.wire.head!} {c.wire[1]!}"
    return
  let some exactState := runCase c cost | throw (IO.userError s!"invalid exact cost for {c.opcode}")
  unless exactState.work == 0 do throw (IO.userError "nonzero exact-budget remainder")
  if cost == 0 then throw (IO.userError s!"zero dispatch cost for {c.opcode}")
  for b in List.range cost do
    if (runCase c b).isSome then throw (IO.userError s!"unexpected success for {c.opcode} at {b}")
  for b in [cost + 31, 0xffffffff] do
    let some out := runCase c b | throw (IO.userError s!"unexpected rejection for {c.opcode} at {b}")
    unless cState out == cState {exactState with work := b - cost} do
      throw (IO.userError s!"unexpected state for {c.opcode} at {b}")
  IO.println (cList ["\"" ++ c.opcode ++ "\"", cSpan c.wire, toString c.lockTime.toNat,
    toString c.sequence.toNat, toString cost, cState exactState] ++ ",")

def main (args : List String) : IO Unit := do
  let mode := args.head?.getD "header"
  if mode == "header" then
    IO.println ("static const State initial = " ++ cState (initial 0) ++ ";")
    IO.println "static const Case cases[] = {"
  for (c, i) in cases.zipIdx do dumpCase i c mode
  if mode == "header" then IO.println "};"
