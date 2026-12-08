import RegScript.Model

namespace RegScript

namespace PolicyNumber

/-- The sign bit belongs to the last byte of a Bitcoin Script number. -/
def decode (bytes : Bytes) : Int :=
  match bytes.reverse with
  | [] => 0
  | top :: rest =>
    let magnitude := rest.foldl (fun n b => n * 256 + b.toNat) (top.toNat % 128)
    if top.toNat ≥ 128 then -(Int.ofNat magnitude) else Int.ofNat magnitude

def int64 (bytes : Bytes) : Option Int := do
  guard (bytes.length ≤ 9)
  let x := decode bytes
  guard (-(2 ^ 63) ≤ x && x < 2 ^ 63)
  return x

/-- Encode a signed magnitude, extending with a sign byte when necessary. -/
private def encodeMagnitude (n : Nat) (negative : Bool) : Bytes :=
  let sign : UInt8 := if negative then 0x80 else 0
  if n < 128 then [n.toUInt8 ||| sign]
  else if n < 256 then [n.toUInt8, sign]
  else n.toUInt8 :: encodeMagnitude (n / 256) negative
termination_by n
decreasing_by omega

def encode (x : Int) : Bytes :=
  if x = 0 then [] else encodeMagnitude x.natAbs (x < 0)

def unsignedWord (x : Int) : Nat := (x % (2 ^ 64)).toNat

def encodeWord (x : Int) : Bytes :=
  let n := unsignedWord x
  encode (if n < 2 ^ 63 then Int.ofNat n else Int.ofNat n - 2 ^ 64)

def timelockAmount (bytes : Bytes) : Option Nat := do
  guard (bytes.length ≤ 5)
  let x := decode bytes
  guard (0 ≤ x && encode x == bytes)
  return x.toNat

end PolicyNumber

end RegScript
