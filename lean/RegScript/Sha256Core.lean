/-! FIPS 180-4 SHA-256 block schedule and state transition. The same
word program can be instantiated with machine integers or circuit wires. -/
namespace RegScript.Sha256Core

structure State (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α
  g : α
  h : α

def State.map (f : α → β) (s : State α) : State β :=
  ⟨f s.a, f s.b, f s.c, f s.d, f s.e, f s.f, f s.g, f s.h⟩

structure Ops (α : Type) where
  literal : UInt32 → α
  add : α → α → α
  xor : α → α → α
  choose : α → α → α → α
  majority : α → α → α → α
  rotate : α → UInt32 → α
  shift : α → UInt32 → α

def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]


@[inline] def round (ops : Ops α) (pair : Array α × State α) (i : Nat) : Array α × State α :=
  let (words, s) := pair
  let read (ws : Array α) (n : Nat) := ws[n]?.getD (ops.literal 0)
  let w := if 16 ≤ i then
    let x := read words (i-15)
    let y := read words (i-2)
    let small0 := ops.xor (ops.xor (ops.rotate x 7) (ops.rotate x 18)) (ops.shift x 3)
    let small1 := ops.xor (ops.xor (ops.rotate y 17) (ops.rotate y 19)) (ops.shift y 10)
    words.push (ops.add (ops.add small1 (read words (i-7))) (ops.add small0 (read words (i-16))))
    else words
  let big0 := ops.xor (ops.xor (ops.rotate s.a 2) (ops.rotate s.a 13)) (ops.rotate s.a 22)
  let big1 := ops.xor (ops.xor (ops.rotate s.e 6) (ops.rotate s.e 11)) (ops.rotate s.e 25)
  let t1 := ops.add (ops.add (ops.add s.h big1) (ops.choose s.e s.f s.g))
    (ops.add (ops.literal constants[i]!) (read w i))
  let t2 := ops.add big0 (ops.majority s.a s.b s.c)
  (w, ⟨ops.add t1 t2,s.a,s.b,s.c,ops.add s.d t1,s.e,s.f,s.g⟩)

def block (ops : Ops α) (initial : State α) (words : Array α) : State α :=
  let s := ((List.range 64).foldl (round ops) (words,initial)).2
  ⟨ops.add initial.a s.a, ops.add initial.b s.b, ops.add initial.c s.c, ops.add initial.d s.d,
   ops.add initial.e s.e, ops.add initial.f s.f, ops.add initial.g s.g, ops.add initial.h s.h⟩

end RegScript.Sha256Core
