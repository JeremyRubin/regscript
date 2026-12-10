import RegScript.SignatureSite
import RegScript.PolicyNumber

namespace RegScript.VM
open PolicyNumber

def boolValue (v : Bool) : Bytes := if v then [1] else []

/-- Align bit vectors at byte zero and extend the shorter one with zeroes. -/
def paddedZip (f : UInt8 → UInt8 → UInt8) : Bytes → Bytes → Bytes
  | [], bs => bs.map (f 0)
  | as, [] => as.map (f · 0)
  | a :: as, b :: bs => f a b :: paddedZip f as bs

def timelock (ctx : Context) (op : UInt8) (v : Bytes) : Option Unit := do
  let n ← timelockAmount v
  let l := ctx.lockTime.toNat
  let s := ctx.sequence.toNat
  match op with
  | 0x11 => guard (s != 0xffffffff && n ≤ l && l < 500000000)
  | 0x1c => guard (s != 0xffffffff && 500000000 ≤ n && n ≤ l)
  | 0x12 | 0x1d =>
    guard ((ctx.version % (2^32)).toNat ≥ 2 && s < 2^31)
    guard (s.testBit 22 == (op == 0x1d) && n ≤ s % 65536)
  | _ => none

def validDomain (w : Nat) (fields : Bytes) : Bool := Id.run do
  let get := fun i => unsigned ((fields.drop (i * w)).take w)
  let p := get 0
  let a := get 1
  let b := get 2
  let x := get 3
  let y := get 4
  let n := get 5
  return fields.head? != some 0 && p ≥ 5 && p % 2 == 1 && n ≥ 2 &&
    a < p && b < p && x < p && y < p && y^2 % p == (x^3 + a*x + b) % p

def loadDomain (st : Machine) (bytes : Bytes) : Option Machine := do
  let w :: fields := bytes | none
  let width := w.toNat
  if width = 0 then
    let (id, []) ← readCompact fields | none
    if h : id < 2 then return { st with curve := .named ⟨id,h⟩ } else none
  else
    guard (width ≤ 66 && fields.length == 6 * width)
    let st ← st.debit (units (1 + 6 * width) + 4 * (units width)^2)
    guard (validDomain width fields)
    return { st with curve := .explicit width fields }

def schnorrParams : Domain → Nat × Nat
  | .named id => if id.val = 0 then (32,199) else (66,2999)
  | .explicit w _ =>
    (w, max ((10 * w + 4) * (units w)^2) (199 + w * (50 + 4 * ((w + 3) / 4)^2)))

def policyHashWork (op : UInt8) (length : Nat) : Nat :=
  let blocks := (length + 72) / 64
  1 + blocks + (if op ≥ 0x0e then 2 else 0) +
    (if op = 0x0c then (blocks + 3) / 4 else if op = 0x0f then 1 else 0)

def hashValue (ctx : Context) (op : UInt8) (v : Bytes) : Option Bytes := do
  let hash := fun (f : Bytes → Bytes) (width : Nat) (input : Bytes) => do
    let result := f input
    guard (result.length == width)
    return result
  match op with
  | 0x0c => hash ctx.ripemd160 20 v
  | 0x0d => hash ctx.sha1 20 v
  | 0x0e => hash ctx.sha256 32 (← hash ctx.sha256 32 v)
  | 0x0f => hash ctx.ripemd160 20 (← hash ctx.sha256 32 v)
  | _ => none

def selectHere (frame : ExecFrame) (offset : Nat) (st : Machine) : Option Machine := do
  let paid ← st.debit (units frame.byteLength)
  let index ← frame.siteAt offset
  guard (index < 0xffffffff)
  return { paid with site := index }

/-- The scanner frames operands and handles upgrade markers before execution.
The caller debits the common dispatch charge before calling this function. -/
def policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (args : Bytes) (st : Machine) : Option Machine := do
  let get := st.source frame.ordinals.head?
  let write := st.write dst
  let priced := fun (v : Bytes) => do (← st.debit (units v.length)).write dst v
  match args with
  | 0x00 :: rest =>
    let (n,v) ← readCompact rest
    guard (v.length == n && n ≤ 520)
    priced v
  | [0x01] =>
    let (n,stream) ← readCompact st.stream
    guard (n ≤ 520)
    let (v,st) ← ({ st with stream }).read n
    (← st.debit (units n)).write dst v
  | [0x02,a,b] =>
    let x ← get a
    let y ← get b
    (← st.debit (units (max x.length y.length))).write dst (boolValue (x == y))
  | 0x23 :: desc => if dst = 0 then loadDomain st desc else none
  | [0x1b,0xfe,reg] =>
    guard (dst == 0 && reg.toNat < 15)
    let selected ← selectHere frame offset st
    selected.write reg.toNat (bigEndian selected.site 4)
  | [0x1b,0xff] =>
    guard (dst == 0)
    selectHere frame offset st
  | [0x1b,sel] =>
    guard (dst == 0)
    let value ← get sel
    guard (value.length ≤ 4)
    return { st with site := unsigned value }
  | [op,a,b] =>
    let x ← get a
    let y ← get b
    match op with
    | 0x04 | 0x05 | 0x06 | 0x07 =>
      let left ← int64 x
      let right ← int64 y
      write (match op with
        | 0x04 => encodeWord (left + right)
        | 0x05 => encodeWord (left - right)
        | 0x06 => boolValue (left == right)
        | _ => boolValue (left < right))
    | 0x08 | 0x09 | 0x25 | 0x26 | 0x27 =>
      let paid ← st.debit (units (x.length + y.length))
      let v := match op with
        | 0x08 => boolValue (scriptTruthy x && scriptTruthy y)
        | 0x09 => boolValue (scriptTruthy x || scriptTruthy y)
        | 0x25 => paddedZip (· ^^^ ·) x y
        | 0x26 => paddedZip (· &&& ·) x y
        | _ => paddedZip (· ||| ·) x y
      paid.write dst v
    | _ => none
  | [0x20,high,a,b] =>
    let x ← int64 (← get a)
    let y ← int64 (← get b)
    let product := unsignedWord x * unsignedWord y
    let paid ← st.debit 1
    let mid ← paid.write high.toNat (encodeWord (Int.ofNat (product / 2^64)))
    mid.write dst (encodeWord (Int.ofNat product))
  | [0x24,a,b,c] =>
    let pk ← get a
    let sig ← get b
    let msg ← get c
    let (w,cost) := schnorrParams st.curve
    guard (pk.length == w && sig.length == 2*w && msg.length == 32)
    let paid ← st.debit cost
    paid.write dst (boolValue (ctx.schnorr st.curve pk sig msg))
  | [0x16] => write (encode (Int.ofNat st.stack.length))
  | [0x1a] =>
    let v :: rest := st.alt | none
    let paid ← st.debit (units v.length)
    ({ paid with alt := rest }).write dst v
  | [0x1e,_] | [0x1f,_] => if dst = 0 then some st else none
  | [op,a] =>
    let v ← get a
    match op with
    | 0x03 | 0x0a | 0x28 | 0x29 =>
      let paid ← st.debit (units v.length)
      paid.write dst (match op with
        | 0x03 => boolValue (scriptTruthy v)
        | 0x0a => boolValue (!(scriptTruthy v))
        | 0x28 => v.map (fun b => b ^^^ 255)
        | _ => v.reverse)
    | 0x0b => write (encode (Int.ofNat v.length))
    | 0x0c | 0x0d | 0x0e | 0x0f =>
      let paid ← st.debit (policyHashWork op v.length)
      paid.write dst (← hashValue ctx op v)
    | 0x11 | 0x12 | 0x1c | 0x1d =>
      guard (dst == 0)
      timelock ctx op v
      return st
    | 0x13 =>
      guard (dst == 0)
      let paid ← st.debit (units v.length)
      guard (scriptTruthy v)
      return paid
    | 0x15 => priced v
    | 0x17 | 0x18 =>
      let idx ← int64 v
      guard (0 ≤ idx)
      let i := idx.toNat
      let item ← st.stack[i]?
      let take := op == 0x18
      let paid ← st.debit (units item.length + if take then i else 0)
      let next := if take then { paid with stack := paid.stack.eraseIdx i } else paid
      next.write dst item
    | 0x19 =>
      guard (dst == 0 && st.stack.length + st.alt.length < 1000)
      let paid ← st.debit (units v.length)
      return { paid with alt := v :: paid.alt }
    | _ => none
  | _ => none

end RegScript.VM
