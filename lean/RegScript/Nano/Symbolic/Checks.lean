import RegScript.Nano.Symbolic.Unpack
import RegScript.Nano.Symbolic.StreamLiteral
import RegScript.Nano.Symbolic.Reduction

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

end RegScript.NanoBase.Symbolic.Checks
