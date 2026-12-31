import RegScript.Nano.Circuit.CircuitWord
import RegScript.Nano.Values.ValueALU
import RegScript.Nano.Arithmetic
import RegScript.Nano.Encoding.Bytes
import RegScript.ReleaseWords
import RegScript.CPolicyBytes

namespace RegScript.NanoBase.Opcode

private def xorByte (a b : UInt8) := (xor32 a.toUInt32 b.toUInt32).toUInt8
private def notByte (a : UInt8) := (nand32 a.toUInt32 a.toUInt32).toUInt8
private def andByte (a b : UInt8) := notByte (nand32 a.toUInt32 b.toUInt32).toUInt8
private def orByte (a b : UInt8) := (nand32 (notByte a).toUInt32 (notByte b).toUInt32).toUInt8

def byteOutput (k : VM.CPolicyBytes.Kind) (a b : Bytes) : Bytes :=
  match k with
  | .xor => VM.paddedZip xorByte a b
  | .and => VM.paddedZip andByte a b
  | .or => VM.paddedZip orByte a b
  | .invert => a.map notByte
  | .reverse => a.reverse

theorem byteOutput_eq : byteOutput = VM.CPolicyBytes.Kind.output := by
  funext k a b
  cases k <;> simp only [byteOutput, VM.CPolicyBytes.Kind.output]
  all_goals congr 1 <;> funext x <;> try funext y
  all_goals simp only [xorByte, xor32_eq, andByte, orByte, notByte, nand32]
  all_goals first | (rw [show (255 : UInt8) = -1 by decide, UInt8.xor_neg_one]; bv_normalize) | bv_normalize

def truth (v : Bytes) : Bool := !(v.all fun b => byteEq b 0)

theorem truth_eq : truth = ReleaseWords.truth := by
  funext v
  simp only [truth,byteEq_eq,ReleaseWords.truth]

open ReleaseWords

def operand (e : Effects σ) : Step σ (UInt8 × Bytes) := do
  let sel ← e.codeByte
  return (sel,← e.source sel)

def publish (e : Effects σ) (dst high : Nat) (result : Option (Bytes × Option Bytes)) : Step σ Unit := do
  let (low,upper) ← liftM result
  if let some v := upper then e.write high v
  e.write dst low

def stage (e : Effects σ) (op : UInt8) (dst high : Nat) : Step σ Unit := do
  let (sx,x) ← operand e
  let (sy,y) ← operand e
  publish e dst high (ValueALU.operate op sx sy x y)

private theorem numeric_read (e : Effects σ) :
    ReleaseWords.readNumber e = (do let (s,v) ← operand e; liftM (ReleaseWords.numeric s v)) := by
  simp [ReleaseWords.readNumber,operand,bind_assoc]

private theorem lifted (o : Option α) (s : σ) :
    (liftM o : Step σ α) s = o.map (fun x => (x,s)) := by cases o <;> rfl

private theorem publish_none (e : Effects σ) (d h : Nat) (s : σ) :
    publish e d h none s = none := rfl

private theorem stage_eq (e : Effects σ) (op : UInt8) (dst high : Nat) : stage e op dst high =
    (do let x ← ReleaseWords.readNumber e
        let y ← ReleaseWords.readNumber e
        publish e dst high (ValueALU.outcome op x y)) := by
  rw [numeric_read]
  funext s
  simp only [stage,ValueALU.operate_eq,ValueALU.reference,bind,StateT.bind]
  cases h : operand e s with
  | none => rfl
  | some left =>
    rcases left with ⟨⟨sx,x⟩,t⟩
    cases h2 : operand e t with
    | none =>
      cases hx : ReleaseWords.numeric sx x <;>
        simp only [Option.bind_some,Option.bind_none,hx,lifted,Option.map_none,Option.map_some,h2]
    | some right =>
      rcases right with ⟨⟨sy,y⟩,u⟩
      cases hx : ReleaseWords.numeric sx x <;> cases hy : ReleaseWords.numeric sy y <;>
        simp only [Option.bind_some,Option.bind_none,hx,hy,lifted,Option.map_none,Option.map_some,h2,publish_none]

private theorem written (e : Effects σ) (dst high : Nat) (op : UInt8) (x y : UInt64) :
    publish e dst high (ValueALU.outcome op x y) =
      (match op with
       | 4 => e.write dst (word (x.toNat+y.toNat))
       | 5 => e.write dst (word (x-y).toNat)
       | 6 => e.write dst (ReleaseWords.predicate (x == y))
       | 7 => e.write dst (ReleaseWords.predicate (x < y))
       | 0x20 => do e.write high (word (x.toNat*y.toNat / 2^64)); e.write dst (word (x.toNat*y.toNat))
       | _ => failure) := by
  rw [ValueALU.outcome_eq]
  split <;> first | rfl | (split <;> first | contradiction | rfl)

/-- Only the four single-word operations use this dispatch. Packed
products are decoded and metered by the product handler. -/
abbrev arithmeticKind (k : Nat) := k=4 ∨ k=5 ∨ k=6 ∨ k=7

theorem arithmeticKind_iff (op : UInt8) :
    arithmeticKind op.toNat ↔ op=4 ∨ op=5 ∨ op=6 ∨ op=7 := by
  simp only [arithmeticKind,← UInt8.toNat_inj]
  rfl

theorem arithmetic_eq (e : Effects σ) (op : UInt8) (dst : Nat) (live : arithmeticKind op.toNat) :
    stage e op dst 0 = ReleaseWords.arithmetic e op dst := by
  have kinds := (arithmeticKind_iff op).mp live
  rcases kinds with rfl | rfl | rfl | rfl <;>
    simp only [ReleaseWords.arithmetic,stage_eq,written] <;> rfl

end RegScript.NanoBase.Opcode
