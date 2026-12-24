import RegScript.ReleaseProductFields
import RegScript.CSource.Policy.Arithmetic

namespace RegScript.ReleaseProduct
open ReleaseWords CSource VM.CPolicyArithmetic

/-- Keep the two carries separate, as in rs_accumulate. -/
def limbs (a b c d : UInt64) : UInt64 × UInt64 :=
  addWord (addWord (a * b, ReleaseArithmetic.high a b) c) d

theorem limbs_eq (a b c d : UInt64) :
    wide (limbs a b c d) = a.toNat * b.toNat + c.toNat + d.toNat := by
  have hi : ReleaseArithmetic.high a b = highWord a b :=
    UInt64.toNat.inj ((ReleaseArithmetic.high_eq a b).trans (highWord_correct a b).symm)
  rw [limbs,hi,mulAdd_correct]

def store (e : Effects σ) (lo hi : Nat) (total : Nat) : Step σ Unit := do
  e.write hi (word (total / 2^64))
  e.write lo (word total)

def put (e : Effects σ) (lo hi : Nat) (p : UInt64 × UInt64) : Step σ Unit := do
  ReleaseArithmetic.put e hi p.2
  ReleaseArithmetic.put e lo p.1

theorem put_eq (e : Effects σ) (lo hi : Nat) (p : UInt64 × UInt64) :
    put e lo hi p = store e lo hi (wide p) := by
  have bound := p.1.toNat_lt
  have high : wide p / 2^64 = p.2.toNat := by unfold wide; omega
  have low : (wide p).toUInt64.toNat = p.1.toNat := by
    simp only [UInt64.toNat_ofNat',wide]; omega
  rw [put,store,ReleaseArithmetic.put_eq,ReleaseArithmetic.put_eq,high,
    ← ReleaseArithmetic.word_mod (wide p),low]

/-- Read every selector before writing either destination. An aliased
register retains the low word. Two pushes append both results. -/
def execute (e : Effects σ) (kind : UInt8) (dst : Nat) : Step σ Unit := do
  let hi ← if kind = 12 then do
    let v ← e.codeByte
    guard (v < 16)
    pure v.toNat
  else pure (kind.toNat % 16)
  e.debit (if kind = 12 then 2 else 1)
  let a ← readNumber e
  let b ← readNumber e
  if kind = 12 then
    let c ← readNumber e
    let d ← readNumber e
    store e dst hi (a.toNat * b.toNat + c.toNat + d.toNat)
  else store e dst hi (a.toNat * b.toNat)

def source (e : Effects σ) (kind : UInt8) (dst : Nat) : Step σ Unit := do
  let hi ← if kind = 12 then do
    let v ← e.codeByte
    guard (v < 16)
    pure v.toNat
  else pure (kind.toNat % 16)
  e.debit (if kind = 12 then 2 else 1)
  let a ← ReleaseArithmetic.read e
  let b ← ReleaseArithmetic.read e
  if kind = 12 then
    let c ← ReleaseArithmetic.read e
    let d ← ReleaseArithmetic.read e
    put e dst hi (limbs a b c d)
  else put e dst hi (a * b,ReleaseArithmetic.high a b)

theorem source_eq (e : Effects σ) (kind : UInt8) (dst : Nat) :
    source e kind dst = execute e kind dst := by
  have product (a b : UInt64) :
      wide (a * b, ReleaseArithmetic.high a b) = a.toNat * b.toNat := by
    simp only [wide,UInt64.toNat_mul,ReleaseArithmetic.high_eq]
    exact Nat.mod_add_div _ _
  simp only [source,execute,ReleaseArithmetic.read_eq,put_eq,limbs_eq,product]

end RegScript.ReleaseProduct
