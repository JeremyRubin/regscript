import RegScript.Common

namespace RegScript.VM.Schnorr

structure Parameters where
  width : Nat
  p : Nat
  a : Nat
  b : Nat
  gx : Nat
  gy : Nat
  n : Nat

def fromBytes (v : Bytes) : Nat := v.foldl (fun n b => n * 256 + b.toNat) 0

def parameters : Domain → Parameters
  | .named id =>
    if id.val = 0 then
      ⟨32, 2^256 - 2^32 - 977, 0, 7,
       0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
       0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141⟩
    else
      ⟨66, 2^521 - 1, 2^521 - 4,
       0x51953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00,
       0xC6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
       0x11839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650,
       0x1FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409⟩
  | .explicit w fields =>
    let field := fun i => fromBytes ((fields.drop (i*w)).take w)
    ⟨w, field 0, field 1, field 2, field 3, field 4, field 5⟩

structure Point where
  x : Int
  y : Int
  z : Int

def inf : Point := ⟨0,1,0⟩

/-- Field operations shared by the native and limb-based verifiers.
Euclid needs the strict decrease of the remainder for termination. -/
structure Arithmetic where
  addNat : Nat → Nat → Nat
  subNat : Nat → Nat → Nat
  mulNat : Nat → Nat → Nat
  modNat : Nat → Nat → Nat
  divMod : Nat → Nat → Nat × Nat
  addInt : Add Int
  subInt : Sub Int
  mulInt : Mul Int
  modInt : Mod Int
  powInt : HPow Int Nat Int
  remainder_lt : ∀ a b, b ≠ 0 → (divMod a b).2 < b

def nativeArithmetic : Arithmetic :=
  ⟨(· + ·), (· - ·), (· * ·), (· % ·), fun a b => (a/b, a%b),
   inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   fun _ _ h => Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

def point (ops : Arithmetic) (p x y z : Int) : Point :=
  letI := ops.modInt
  if z % p = 0 then inf else ⟨x % p, y % p, z % p⟩

def double (ops : Arithmetic) (p a : Int) (q : Point) : Point :=
  letI := ops.addInt
  letI := ops.subInt
  letI := ops.mulInt
  letI := ops.modInt
  letI := ops.powInt
  Id.run do
    if q.z = 0 then return inf
    let s := 4*q.x*q.y^2 % p
    let m := (3*q.x^2 + a*q.z^4) % p
    let nx := (m^2 - 2*s) % p
    return point ops p nx (m*(s-nx) - 8*q.y^4) (2*q.y*q.z)

/-- Composite moduli make the proposal's exact branch and scaling choices
observable. In particular a failed inversion at the end means false. -/
def add (ops : Arithmetic) (p a : Int) (q t : Point) : Point :=
  letI := ops.subInt
  letI := ops.mulInt
  letI := ops.modInt
  letI := ops.powInt
  Id.run do
    if q.z = 0 then return t
    if t.z = 0 then return q
    let u := q.x*t.z^2 % p
    let s := q.y*t.z^3 % p
    let h := (t.x*q.z^2 - u) % p
    let r := (t.y*q.z^3 - s) % p
    if h = 0 then return if r = 0 then double ops p a q else inf
    let v := u*h^2 % p
    let j := h^3 % p
    let nx := (r^2 - j - 2*v) % p
    return point ops p nx (r*(v-nx) - s*j) (q.z*t.z*h)

def powMod (ops : Arithmetic) (p base exponent : Nat) : Nat :=
  if exponent = 0 then ops.modNat 1 p
  else
    let e := powMod ops p (ops.modNat (ops.mulNat base base) p) (exponent / 2)
    if exponent % 2 = 0 then e else ops.modNat (ops.mulNat e base) p
termination_by exponent
decreasing_by omega

/-- Euclid, retaining the coefficient of the original denominator. -/
def inverseAux (ops : Arithmetic) (modulus a b : Nat) (x y : Int) : Option Int :=
  letI := ops.modInt
  letI := ops.subInt
  letI := ops.mulInt
  if _h : b = 0 then
    if a = 1 then some (x % Int.ofNat modulus) else none
  else
    let qr := ops.divMod a b
    inverseAux ops modulus b qr.2 y (x - Int.ofNat qr.1 * y)
termination_by b
decreasing_by exact ops.remainder_lt a b _h

def taggedHash (sha : Bytes → Bytes) (tag : String) (payload : Bytes) : Bytes :=
  let t := sha tag.toUTF8.data.toList
  sha (t ++ t ++ payload)

def challenge (sha : Bytes → Bytes) (width : Nat) (payload : Bytes) : Nat :=
  let first := taggedHash sha "BIP0340/challenge" payload
  let extra := (List.range ((width - 1) / 32)).flatMap fun i =>
    taggedHash sha "RegisterScript/BIP340SCHNORR/expand" ((i+1).toUInt8 :: payload)
  fromBytes ((first ++ extra).take width)

def multiplyAddWith (ops : Arithmetic) (p a : Int) (g negKey : Point) (s e : Nat) : Point := Id.run do
  let both := add ops p a g negKey
  let mut acc := inf
  for bit in (List.range ((max s e).log2 + 1)).reverse do
    let term := if s.testBit bit then (if e.testBit bit then both else g)
                else if e.testBit bit then negKey else inf
    acc := add ops p a (double ops p a acc) term
  return acc

def finalWith (ops : Arithmetic) (invOf : Nat → Nat → Option Int) (p : Nat) (r : Int) (q : Point) : Bool :=
  letI := ops.mulInt
  letI := ops.modInt
  letI := ops.powInt
  if q.z = 0 then false else
    match invOf p q.z.toNat with
    | none => false
    | some iz => q.x * iz^2 % Int.ofNat p == r && (q.y * iz^3 % Int.ofNat p) % 2 == 0

def checkUsing (ops : Arithmetic) (rootOf : Nat → Nat → Nat) (invOf : Nat → Nat → Option Int)
    (multiplyAdd : Int → Int → Point → Point → Nat → Nat → Point)
    (c : Parameters) (key r s : Nat) (digest : Unit → Nat) : Bool :=
  if key < c.p ∧ r < c.p ∧ s < c.n ∧ c.p % 4 = 3 then
    let cube := ops.mulNat (ops.mulNat key key) key
    let rhs := ops.addNat (ops.addNat cube (ops.mulNat c.a key)) c.b
    let u := ops.modNat rhs c.p
    let root := rootOf c.p u
    if ops.modNat (ops.mulNat root root) c.p = u then
      let y := if root % 2 = 1 then ops.subNat c.p root else root
      let p := Int.ofNat c.p
      let negKey := point ops p key (- Int.ofNat y) 1
      let g := point ops p c.gx c.gy 1
      let e := ops.modNat (digest ()) c.n
      finalWith ops invOf c.p r (multiplyAdd p c.a g negKey s e)
    else false
  else false

def verifyUsing (ops : Arithmetic) (rootOf : Nat → Nat → Nat) (invOf : Nat → Nat → Option Int)
    (multiplyAdd : Int → Int → Point → Point → Nat → Nat → Point)
    (sha : Bytes → Bytes) (domain : Domain) (pk sig msg : Bytes) : Bool :=
  let c := parameters domain
  if pk.length != c.width || sig.length != 2*c.width || msg.length != 32 then false else
    let r := sig.take c.width
    checkUsing ops rootOf invOf multiplyAdd c (fromBytes pk) (fromBytes r) (fromBytes (sig.drop c.width))
      (fun _ => challenge sha c.width (r ++ pk ++ msg))

def rootWith (ops : Arithmetic) (p u : Nat) := powMod ops p u (ops.addNat p 1 / 4)

def invertWith (ops : Arithmetic) (p z : Nat) := inverseAux ops p p z 0 1

def verifyWith (ops : Arithmetic) := verifyUsing ops (rootWith ops) (invertWith ops) (multiplyAddWith ops)

abbrev verify := verifyWith nativeArithmetic

end RegScript.VM.Schnorr
