import RegScript.Nano.Symbolic.Spend

namespace RegScript.NanoBase.Symbolic.Checks
open ShaMessage Std.Tactic.BVDecide

/-- Compile once, then supply both accepting and rejecting inputs to the
same reconstructed rows. These checks also exercise exporter success. -/
private def check (p : Predicate) (yes no : Vector UInt8 n) : Bool :=
  match WordSchedule.compile p with
  | .error _ => false
  | .ok (i,rows) =>
    match WordSchedule.reconstruct i rows with
    | none => false
    | some q => q.eval (assignment yes) && !(q.eval (assignment no))

#guard check (branch 0 (symbolic 8) (.const true) (.const false))
  #v[0,0,0,0,0,0,0,128] (Vector.replicate 8 0)

private def reduction (flags : UInt8) : Bool :=
  match ReleaseReduction.output 7 flags [255,7] [5,7] with
  | none => false
  | some expected =>
    let input := symbolic 4
    let result := Reduction.compile 7 flags (input.take 2) (input.drop 2)
    check (verify result (expected.map literal)) #v[255,7,5,7] #v[7,7,7,7]

-- Four output bytes for every mode, first immediate and then vector.
#guard ([3,11,19,27,35,43,131,139,147,155,163,171] : List UInt8).all reduction

-- Truncation would make 256 indistinguishable from zero.
#guard check (verify (Reduction.compile 0 0 (symbolic 2) []) [literal 0])
  #v[0,0] #v[255,1]

private def literalRead : Predicate :=
  let initial : State := {banks := [], ages := [], stream := symbolic 4, remaining := 1}
  (Frame.streamLiteral 0 [] initial).accept fun s =>
    equal (s.registers 0 ++ s.stream) ([7,8,9].map literal)

-- The same circuit handles different splits of the payload and remaining stream.
#guard check literalRead #v[1,7,8,9] #v[4,7,8,9]
#guard check literalRead #v[3,7,8,9] #v[253,1,0,7]

private def compactWord (n : Nat) : Predicate :=
  (Frame.parseCompact (symbolic 9)).accept fun p =>
    .literal (.bin p.1 .eq (.const (BitVec.ofNat 64 n)))

#guard check (compactWord 253) #v[253,253,0,0,0,0,0,0,0] #v[254,253,0,0,0,0,0,0,0]
#guard check (compactWord 65536) #v[254,0,0,1,0,0,0,0,0] #v[255,0,0,1,0,0,0,0,0]
#guard check (compactWord (2^32)) #v[255,0,0,0,0,1,0,0,0] #v[255,0,0,0,0,0,0,0,0]

private def unpacked (format : UInt8) (n expected : Nat) : Predicate :=
  (Frame.unpack format (symbolic n)).accept fun x =>
    .literal (.bin x .eq (.const (BitVec.ofNat 64 expected)))

-- Negative zero and a redundant sign byte are noncanonical.
#guard check ((Frame.unpack 0 (symbolic 1)).accept fun _ => .const true) #v[129] #v[128]
#guard check ((Frame.unpack 0 (symbolic 2)).accept fun _ => .const true) #v[128,0] #v[1,0]
#guard check (unpacked 0 9 (2^63)) #v[0,0,0,0,0,0,0,128,128] #v[0,0,0,0,0,0,0,128,0]
#guard check (unpacked 1 2 256) #v[0,1] #v[1,0]
#guard check (unpacked 2 2 256) #v[1,0] #v[0,1]

private def packed (format : UInt8) (expected : List UInt8) : Predicate :=
  (Frame.pack format (Frame.number (symbolic 8))).accept fun v => equal v (expected.map literal)

#guard check (packed 0 [0,0,0,0,0,0,0,128,128]) #v[128,0,0,0,0,0,0,0] (Vector.replicate 8 0)
#guard check (packed 1 []) (Vector.replicate 8 0) #v[0,0,0,0,0,0,0,1]
#guard check (packed 2 [1,0]) #v[0,0,0,0,0,0,1,0] #v[0,0,0,0,0,0,0,1]

-- Encode the public site and flag in test digests so a wrong selection is observable.
private def digestContext : VM.Context :=
  ⟨id, id, id, fun _ _ _ _ => false, fun site flag =>
    if flag = 2 then none else
      some (site.toUInt8 :: List.replicate (if flag = 3 then 30 else 31) flag), 0, 0, 0⟩

private def digestCheck (operand : UInt8) (site : UInt8) : Predicate :=
  let input := symbolic 1
  let s : State := {registers := fun _ => input, banks := [], ages := [], stream := [], remaining := 25}
  (Digest.execute digestContext 41 1 [operand] s).accept fun out =>
    equal (out.registers 1) (literal site :: (List.replicate 31 input).flatten)

#guard check (digestCheck 0x50 41) #v[0x81] #v[0x80]
#guard check (digestCheck 0x10 255) #v[0x83] #v[2]
#guard check (digestCheck 0x50 41) #v[0] #v[3]
#guard check (digestCheck 0x41 41) #v[1] #v[0x81]

private def replay (program : Bytes) (cases : List (Vector UInt8 n × Bool)) : Bool :=
  let host := releaseHost digestContext program
  let schedule := compileRows digestContext program n 10000
  cases.all fun (w, expected) =>
    (ReleaseInterpreter.run host program w.toList 10000).isSome == expected &&
      schedule.eval w == some expected

-- One schedule must handle both arms and both verdicts.
#guard replay (n := 9) [0,0,8,1,1,0x53,0,3,3,0xc1,0x81,120,0xc1,0x81,0]
  [(#v[0,0,0,0,0,0,0,128,120], true), (#v[0,0,0,0,0,0,0,128,0], false),
   (#v[0,0,0,0,0,0,0,0,0], true), (#v[0,0,0,0,0,0,0,0,120], false)]

-- REPEAT through the last possible ordinal, checking each input byte.
#guard replay [0,0x50,255,4,0,1,0xc0,0x30]
  [(Vector.ofFn fun i : Fin 256 => i.val.toUInt8, true),
   (Vector.ofFn fun i : Fin 256 => (i.val % 255).toUInt8, false)]

-- Compare the first SHA-256 byte with the digest prefix of [0].
-- Validate the shared schedule without recursively evaluating the SHA tree.
private def hashed : Bytes := [0,0,1,0x11,32,0,0xc1,0x81,0x6e]

#guard (ReleaseInterpreter.run (releaseHost digestContext hashed) hashed [0] 10000).isSome
#guard (compileRows digestContext hashed 1 10000).rows.size < 4000

-- Read the expected digest and compare against SIGHASH_ALL at site 3.
private def signing : Bytes := [0,0,32,0xd1,0x41,0xc0,1]

private def tx : Host.Tx :=
  ⟨2,0,[⟨Vector.replicate 32 0,0,⟨100,[]⟩,1⟩],[⟨90,[1]⟩]⟩

private def boundDigest : Bool := Id.run do
  let some bytes := Host.sighash Hash.sha256 tx 0 (Spend.leaf signing) none 3 1 | return false
  if h : bytes.length = 32 then
    let w : Vector UInt8 32 := ⟨bytes.toArray, by simp [h]⟩
    let accepts := fun t idx annex ticks =>
      (Spend.compileRows t idx signing annex 32 ticks).eval w == some true
    return accepts tx 0 none 1000 &&
      !accepts {tx with outputs := [⟨89,[1]⟩]} 0 none 1000 &&
      !accepts tx 0 (some [0x50]) 1000 && !accepts tx 1 none 1000 && !accepts tx 0 none 0
  else return false

#guard boundDigest

-- Exercise both encoders directly, including non-byte words.
private def encodersAgree (op : BVUnOp) : Bool := Id.run do
  let x : BVExpr 16 := .append (.var (w := 8) 0) (.var (w := 8) 1) rfl
  let test : Predicate := .literal (.bin (.un op x) .eq x)
  let p : Predicate := .ite test (.const false) (.const true)
  let (i, rs) := WordSchedule.Tree.emit p
  let .ok (j, shared) := WordSchedule.compile p | return false
  return WordSchedule.validate p i rs && rs.size == WordSchedule.Tree.rowBound p &&
    WordSchedule.validate p j shared && shared.size < rs.size

#guard ([.not, .arithShiftRightConst 3, .rotateLeft 2, .rotateRight 3, .clz, .cpop, .reverse]
  : List BVUnOp).all encodersAgree

private def limitCheck : Bool := Id.run do
  let p := circuit digestContext [0,0,1,0xc0,0x81,42] 1 100
  let size := (Schedule.ofPredicate 1 p).rows.size
  let .ok s := Schedule.within 1 p size | return false
  return s.eval #v[42] == some true && s.eval #v[41] == some false &&
    !(Schedule.within 1 p (size-1)).isOk && !(Schedule.within 1 (.const true) 0).isOk

#guard limitCheck

end RegScript.NanoBase.Symbolic.Checks
