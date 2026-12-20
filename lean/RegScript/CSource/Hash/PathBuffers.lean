import RegScript.CSource.Hash.PathCode
import RegScript.CSource.Hash.Scratch
import RegScript.CSource.Value.WriteProgram

namespace RegScript.CSource.PathLoop
open RestrictedC.Verifier (PathSpec)

/-- The node span initially borrows the operand. After a successful
copy it refers to the first size bytes of current. The output of the
digest is a separate, fully written temporary. -/
structure Scratch where
  index : UInt64
  height : Bytes
  address : Bytes
  current : Bytes
  copied : Bool

def Scratch.node (s : Scratch) (original : Bytes) (size : Nat) : Bytes :=
  if s.copied then s.current.take size else original

def initial (p : PathSpec) (index : UInt64) (address current : Bytes) : Scratch :=
  ⟨index,p.initial :: List.replicate 7 0,address,current,false⟩

/-- The first three spans are references to the prefix and the two
arrays. Resolve them after put_be and before overwriting current.
An outer none is a stuck access. A failed digest returns some none. -/
def finish (ctx : VM.Context) (pre : Bytes) (width size count : Nat)
    (left right : Bytes) (s : Scratch) : Option (Option Scratch) := do
  let addr ← (Dispatch.lookup "put_be").bind (WordStore.address width s.index s.address)
  guard (width ≤ s.height.length ∧ width ≤ addr.length ∧ count ≤ 5)
  let parts := [pre,s.height.take width,addr.take width,left,right]
  let some out := Digest.call ctx .sha256 (parts.take count) | return none
  guard (size ≤ out.length ∧ size ≤ s.current.length)
  let current := out.take size ++ s.current.drop size
  return some {s with address := addr, current, copied := true}

/-- Both children are chosen before the index shift. The sibling
offset is an unsigned product inside the single bulk read. -/
def parent (p : PathSpec.Loop) (ctx : VM.Context) (pre siblings original : Bytes)
    (width size : Nat) (h : UInt32) (s : Scratch) : Option (Option Scratch) := do
  let offset := ((h - p.offset.toUInt32) * size.toUInt32).toNat
  guard (offset + size ≤ siblings.length)
  let sibling := (siblings.drop offset).take size
  let right := (s.index &&& 1) != 0
  let child := fun flag => if right == flag then sibling else s.node original size
  let left := child p.siblingLeft
  let other := child p.siblingRight
  guard (p.shift < 64 ∧ p.fromEnd ≤ width ∧ width - p.fromEnd < s.height.length)
  let index := s.index >>> p.shift.toUInt64
  let height := s.height.set (width - p.fromEnd) h.toUInt8
  finish ctx pre width size p.count left other {s with index, height}

/-- The guard controls exit even at zero fuel. Exhaustion with a
true test has no result. The depth bound supplies enough iterations. -/
def loop (p : PathSpec.Loop) (ctx : VM.Context) (pre siblings original : Bytes)
    (width size depth : Nat) (h : UInt32) : Nat → Scratch → Option (Option Scratch)
  | 0, s => do
    guard (depth < h.toNat)
    return some s
  | n+1, s => do
    if depth < h.toNat then return some s
    let some next ← parent p ctx pre siblings original width size h s | return none
    loop p ctx pre siblings original width size depth (h+1) n next

def run (p : PathSpec) (ctx : VM.Context) (pre siblings original : Bytes)
    (width size depth leaf : Nat) (index : UInt64) (address current : Bytes) :
    Option (Option Scratch) := do
  let s := initial p index address current
  let some start ← if leaf = 0 then some (some s)
    else finish ctx pre width size p.leafCount original [] s | return none
  loop p.loop ctx pre siblings original width size depth p.loop.start.toUInt32 depth start

/-- The initialized prefix of height survives a change of level.
Neither of the other arrays needs an initial value. -/
structure Valid (width : Nat) (s : Scratch) : Prop where
  height : HashScratch.Counter width s.height
  address : s.address.length = 8
  current : s.current.length = 32

def Scratch.written (s : Scratch) (width size : Nat) (result : Bytes) : Scratch :=
  {s with
    address := VM.bigEndian s.index.toNat width ++ s.address.drop width,
    current := result ++ s.current.drop size, copied := true}

theorem Valid.write {width size : Nat} {s : Scratch} {bs : Bytes} (ok : Valid width s)
    (fits : width ≤ 8) (small : size ≤ 32) (len : bs.length = size) :
    Valid width (s.written width size bs) := by
  refine ⟨ok.height,?_,?_⟩ <;>
    simp only [Scratch.written,List.length_append,VM.bigEndian_length,List.length_drop,
      ok.address,ok.current,len] <;> omega

theorem finish_eq (ctx : VM.Context) (pre : Bytes) (width size count : Nat)
    (left right : Bytes) (s : Scratch) (ok : Valid width s)
    (hi : width ≤ 8) (small : size ≤ 32) (slots : count ≤ 5) :
    finish ctx pre width size count left right s =
      some ((HashExec.digestN ctx
        ([pre,s.height.take width,VM.bigEndian s.index.toNat width,left,right].take count) size).map
          (s.written width size)) := by
  have h : width ≤ s.height.length := by rw [ok.height.capacity]; exact hi
  have a : width ≤ s.address.length := by rw [ok.address]; exact hi
  have c : size ≤ s.current.length := by rw [ok.current]; exact small
  have fit : width ≤ (VM.bigEndian s.index.toNat width ++ s.address.drop width).length := by
    simp only [List.length_append,VM.bigEndian_length]; omega
  rw [finish,← WordStore.programs.2,WordStore.put_be _ _ _ a]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,fit,h,slots,and_self,↓reduceIte,
    List.take_left' (VM.bigEndian_length _ _),HashExec.digestN]
  cases hit : Digest.call ctx .sha256
      ([pre,s.height.take width,VM.bigEndian s.index.toNat width,left,right].take count) with
  | none => rfl
  | some out =>
    have src : size ≤ out.length := by rw [HashScratch.digest_length hit]; exact small
    simp only [src,c,and_self,↓reduceIte]
    rfl

end RegScript.CSource.PathLoop
