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
  all_goals simp only [xorByte, xor32_eq, andByte, orByte, notByte, nand32] <;> bv_decide

def truth (v : Bytes) : Bool :=
  let zero := fun b => byteEq b 0
  !(v.all zero || match v.reverse with
    | last :: tail => byteEq last 128 && tail.all zero
    | [] => false)

theorem truth_eq : truth = scriptTruthy := by
  funext v
  simp only [truth, byteEq_eq, scriptTruthy]
  cases v.reverse with
  | nil => rfl
  | cons x xs =>
    by_cases h : x = 128
    · subst x; rfl
    · simp [h, beq_eq_false_iff_ne.mpr h]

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

def arithmetic (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  let high ← if op = 0x20 then do
    let h ← e.codeByte
    guard (h < 16)
    e.debit 1
    pure h.toNat
  else pure 0
  stage e op dst high

theorem arithmetic_eq : @arithmetic σ = @ReleaseWords.arithmetic σ := by
  funext e op dst
  simp only [arithmetic,ReleaseWords.arithmetic,stage_eq,written]
  split <;> rfl

end RegScript.NanoBase.Opcode
