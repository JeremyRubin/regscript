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

end RegScript.NanoBase.Symbolic.Checks
