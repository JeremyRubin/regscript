import RegScript.Model

namespace RegScript.VM

inductive Domain where
  | named (id : Fin 2)
  | explicit (width : Nat) (fields : Bytes)
  deriving Repr, DecidableEq

/-- The embedding supplies the cryptographic operations and the spending transaction. -/
structure Context where
  sha256 : Bytes → Bytes
  sha1 : Bytes → Bytes
  ripemd160 : Bytes → Bytes
  schnorr : Domain → Bytes → Bytes → Bytes → Bool
  sighash : Nat → UInt8 → Option Bytes
  lockTime : UInt32
  sequence : UInt32
  version : Int

structure Machine where
  registers : Register → Bytes := fun _ => []
  stream : Bytes := []
  stack : List Bytes := []
  alt : List Bytes := []
  work : Nat := 0
  site : Nat := 0xffffffff
  curve : Domain := .named 1

def units (n : Nat) : Nat := (n + 7) / 8

def Machine.debit (st : Machine) (n : Nat) : Option Machine :=
  if n ≤ st.work then some { st with work := st.work - n } else none

def Machine.read (st : Machine) (n : Nat) : Option (Bytes × Machine) :=
  if n ≤ 520 ∧ n ≤ st.stream.length then
    some (st.stream.take n, { st with stream := st.stream.drop n })
  else none

def Machine.source (st : Machine) (iteration : Option Nat) (sel : UInt8) : Option Bytes :=
  let n := sel.toNat
  if h : n < 15 then some (st.registers ⟨n,h⟩)
  else if 16 ≤ n ∧ n < 32 then some [UInt8.ofNat (n-16)]
  else if 32 ≤ n ∧ n < 48 then some (List.replicate (n-32) 0)
  else if n = 48 then iteration.map (fun i => [UInt8.ofNat i])
  else none

def Machine.write (st : Machine) (dst : Nat) (v : Bytes) : Option Machine := do
  guard (v.length ≤ 520)
  if dst < 15 then
    return { st with registers := fun r => if r.val = dst then v else st.registers r }
  guard (dst = 15 ∧ st.stack.length + st.alt.length < 1000)
  return { st with stack := v :: st.stack }

def unsigned (bytes : Bytes) : Nat :=
  bytes.foldl (fun n b => n * 256 + b.toNat) 0

/-- Callers check the value fits before serializing a fixed-width field. -/
def bigEndian (n width : Nat) : Bytes :=
  (List.range width).reverse.map (fun i => UInt8.ofNat (n >>> (8 * i)))

def littleEndian (bs : Bytes) : Nat :=
  bs.foldr (fun b n => b.toNat + 256 * n) 0

def readCompact (bs : Bytes) : Option (Nat × Bytes) := do
  let tag :: tail := bs | none
  if tag < 253 then return (tag.toNat, tail)
  let (width, lower) := if tag = 253 then (2,253) else if tag = 254 then (4,65536)
    else (8,4294967296)
  let field := tail.take width
  guard (field.length = width)
  let n := littleEndian field
  guard (lower ≤ n)
  return (n, tail.drop width)

end RegScript.VM
