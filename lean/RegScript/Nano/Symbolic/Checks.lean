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
  let initial : State := {banks := [], ages := [], stream := symbolic 4, remaining := .known 1}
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
  (Frame.pack format (Frame.wordNumber (symbolic 8))).accept fun v => equal v (expected.map literal)

#guard check (packed 0 [0,0,0,0,0,0,0,128,128]) #v[0,0,0,0,0,0,0,128] (Vector.replicate 8 0)
#guard check (packed 1 []) (Vector.replicate 8 0) #v[0,0,0,0,0,0,0,1]
#guard check (packed 2 [1,0]) #v[0,1,0,0,0,0,0,0] #v[1,0,0,0,0,0,0,0]

-- Encode the public site and flag in test digests so a wrong selection is observable.
private def digestContext : VM.Context :=
  ⟨id, id, id, fun _ _ _ _ => false, fun site flag =>
    if flag = 2 then none else
      some (site.toUInt8 :: List.replicate (if flag = 3 then 30 else 31) flag), 0, 0, 0⟩

private def digestCheck (operand : UInt8) (site : UInt8) : Predicate :=
  let input := symbolic 1
  let s : State := {registers := fun _ => input, banks := [], ages := [], stream := [], remaining := .known 25}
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
      (Spend.compileRows t idx (fun _ => none) signing annex 32 ticks).eval w == some true
    return accepts tx 0 none 1000 &&
      !accepts {tx with outputs := [⟨89,[1]⟩]} 0 none 1000 &&
      !accepts tx 0 (some [0x50]) 1000 && !accepts tx 1 none 1000 && !accepts tx 0 none 0
  else return false

#guard boundDigest

-- An assigned selector must reach the failing VERIFY. Only an unassigned
-- selector still short-circuits via a success marker during preflight.
private def active (program : Bytes) (w : Vector UInt8 n)
    (path : Option Extensions.TxGet.AuthenticatedPath := none) : Bool :=
  (Spend.compileRows tx 0 (fun _ => path) program none n 1000).eval w == some true

#guard !active [0,0xb0,0x30,0,0x52,0x20] #v[]
#guard !active [0,0xb0,0x30,13,0x52,0x20] #v[]
#guard !active [0,0xb0,0x30,14,0x52,0x20] #v[]
#guard active [0,0xb0,0x30,15,0x52,0x20] #v[]
#guard !active [0,0x20,0xff,16,0x52,0x20] #v[]
#guard active [0,0x20,0xff,23,0x52,0x20] #v[]
#guard !active [0,0x53,0x11,0,2,0xcf,0] #v[]

-- The indexed start is a witness byte. A zero-round CHAIN still consumes
-- the next byte, and its value is checked after the loop.
private def directChain : Bytes :=
  [0,0,1,0x50,0,6,0xe1,0xff,0x31,0,0,0,0xc1,0x81,0x42]

#guard active directChain #v[0,0x42]
#guard !active directChain #v[1,0x42]
#guard !active directChain #v[0,0x43]
#guard !active directChain #v[0]

-- A framed update from SPECSTR IV and an ordinary update over FRAMED
-- JOIN should preserve the identical encoded continuation.
private def framedUpdate : Bytes :=
  [0,0x20,0xff,16,1,1,0x12,0,0xc2,0,1,0x63,0x81,1,0x14,0,2,0,3,0xc2,4]

#guard active framedUpdate #v[0x42]

-- An untrusted continuation must have a valid count even with no parts.
private def resumeEmpty : Bytes := [0,0,40,0x11,0,1,0,0xc1,0]

#guard active resumeEmpty (Vector.replicate 40 0)
#guard !active resumeEmpty ((Vector.replicate 40 0).set 32 1)
#guard !active resumeEmpty ((Vector.replicate 40 0).set 39 32)

private def emptyPath : Extensions.TxGet.AuthenticatedPath :=
  ⟨Vector.replicate 32 2, [], by simp, by decide⟩

-- A path service that authenticates the leaf at depth zero suffices
-- for a zero-depth fold. A missing service fails on the same program.
private def rootOnly : Bytes :=
  [1,32,128,1,0xb0,0x30,6,0x10,0xcf,0,0x10,0xb2,0x32,0,0,0x10,0xc2,0,0x5f,0x80]

#guard active rootOnly #v[] (some emptyPath)
#guard !active rootOnly #v[]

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

-- Compile the same program through the original path split and SELECT.
-- Compare actual exported rows, including the cost of the shared mask.
private def compareRows (program : Bytes) (n : Nat) (test : Nat → Nat → Bool) : Bool :=
  let b := backend ordinary
  let split := {b with compiler := fun host d =>
    {b.compiler host d with join := fun _ _ p a b => Paths.split p (a ()) (b ())}}
  let p := Program.predicate ReleaseControl.frame split (releaseHost digestContext program) program n 10000
  test (Schedule.ofPredicate n p).rows.size (compileRows digestContext program n 10000).rows.size

-- Six independent witness words, six live one-byte results.
private def sixChoices : Bytes :=
  let regs := (List.range 6).map Nat.toUInt8
  [0] ++ regs.flatMap (fun r => [r,8]) ++
    regs.flatMap (fun r => [0x53,r,3,3,0x26+r,1,1,0x26+r,1,0]) ++
    regs.flatMap (fun r => [0xc6+r,0x81,0])

#guard compareRows sixChoices 48 (fun before after => 10 * after < before)
#guard replay sixChoices [(Vector.replicate 48 0, true),
  ((Vector.replicate 48 0).set 7 128, false), ((Vector.replicate 48 0).set 47 1, false)]

-- The two arms differ in just one byte of r1.
private def chooseByte (n : Nat) : Bytes :=
  let arm := fun x => [0x21,n.toUInt8,x] ++ List.replicate (n-1) 0
  [0,0,8,0x53,0,(n+2).toUInt8,(n+2).toUInt8] ++ arm 1 ++ arm 0

private def compareZero (n : Nat) : Bytes :=
  chooseByte n ++ [0xc1,(128+n).toUInt8] ++ List.replicate n 0

#guard compareRows (compareZero 1) 8 (· == ·)
#guard compareRows (compareZero 32) 8 (fun before after => after < before)
#guard replay (compareZero 32) [(Vector.replicate 8 0, true), (#v[0,0,0,0,0,0,0,128], false)]

-- Hash r0 || r1 once. Keep folded hashes when only r1 is hashed.
#guard compareRows (chooseByte 1 ++ [0x12,64,0,1,0xc2,0x81,42]) 8
  (fun before after => after < before)
#guard compareRows (chooseByte 1 ++ [0x12,32,1,0xc2,0x81,42]) 8 (· == ·)

-- Six independent branches write different cells in a twelve-byte
-- array. Only the true arms verify r6 and pay for that extra check.
private def bankChoices : Bytes :=
  let regs := (List.range 6).map Nat.toUInt8
  let store := fun i => [0xb7,0xa6,0,255,i]
  let load := fun i => [0xb8,0x40,255,i]
  [1,129,16,12] ++ regs.flatMap (fun r => [r,8]) ++ [6,1,0x27,1,1] ++
    regs.flatMap (fun r => [0x53,r,8,5,0xc6,0x81,7] ++ store r ++ store (r+6)) ++
    regs.flatMap (fun r => load r ++ [0xc8,0x81,0] ++ load (r+6) ++ [0xc8,0x81,1])

private def bankInput (flag : UInt8) (last : UInt8) : Vector UInt8 49 :=
  ((Vector.replicate 49 0).set 0 flag).set 48 last

#guard compareRows bankChoices 49 (fun before after => after * 5 < before)
#guard replay bankChoices [(bankInput 0 0,true),(bankInput 1 7,false)]

-- Count live continuations directly. Rejected guard edges do not run the suffix.
private def liveCount : Paths State → Nat
  | .reject => 0
  | .done _ => 1
  | .split _ a b => liveCount a + liveCount b

private def joined (program : Bytes) (n : Nat) : Bool := Id.run do
  let some (d, cost) := ReleaseDirectory.parse program | return false
  let .code main := ReleaseControl.scan d none d.main | return false
  let c := (backend ordinary).compiler (releaseHost digestContext program) d
  let count := fun (compiler : Control.Compiler State) =>
    liveCount (Control.block compiler (Control.invokeFuel compiler [] 0) [] 0
      (start d n (10000-cost)) main)
  return count {c with join := fun _ _ p a b => Paths.split p (a ()) (b ())} == 64 && count c == 1

#guard joined bankChoices 49
#guard joined sixChoices 48

-- The final comparison is cheap locally, but the loop still has a
-- continuation. Specializing here would double the paths per iteration.
private def repeatedChoice : Bytes :=
  let body := (compareZero 1).drop 1
  [0,0x50,5,body.length.toUInt8] ++ body

-- A predicate-producing instruction before each IF must not fork the
-- machine before the join can run. NOT writes an eight-byte word.
private def computedChoice : Bytes :=
  let body := [0,1,0xb0,10,0] ++ (compareZero 1).drop 3
  [0,0x50,5,body.length.toUInt8] ++ body

#guard joined computedChoice 6
#guard replay computedChoice [(#v[1,2,3,4,5,128],true),(#v[1,2,3,4,0,128],false)]

#guard joined repeatedChoice 48
#guard replay repeatedChoice [(Vector.replicate 48 0,true),
  ((Vector.replicate 48 0).set 47 128,false)]

-- Only the true arm verifies the last byte. The common final comparison
-- costs two ticks, exposing the selected balance after the join.
private def paidCheck (budget : Nat) (flag last : UInt8) (expected : Bool) : Bool :=
  let program : Bytes := [0,0,8,1,1,0x53,0,3,0,0xc1,0x81,7,0xc0,0]
  let w := #v[flag,0,0,0,0,0,0,0,last]
  let host := releaseHost digestContext program
  (ReleaseInterpreter.run host program w.toList budget).isSome == expected &&
    (compileRows digestContext program 9 budget).eval w == some expected

#guard paidCheck 5 0 0 true
#guard paidCheck 6 1 7 false
#guard paidCheck 7 1 7 true
#guard paidCheck 7 1 0 false

end RegScript.NanoBase.Symbolic.Checks
