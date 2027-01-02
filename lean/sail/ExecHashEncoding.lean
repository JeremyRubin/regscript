import RegScript.Extensions.Instructions
import ExecHashFrame

/-! Physical hash headers and their normalized operands. The short forms
    consume exactly four header bytes, keeping continuation offsets physical. -/
namespace RegScript.RV64.SailProof.HashOp

open Extensions

structure PathFields where
  tag : UInt8
  pair : UInt8
  mode : UInt8
  widths : UInt8
  last : UInt8

namespace PathFields

def wire (f : PathFields) : Bytes :=
  f.tag :: f.pair :: f.mode :: f.widths :: (if 128 ≤ f.tag then [] else [f.last])

def pre (f : PathFields) := f.tag % 128

def index (f : PathFields) := if 128 ≤ f.tag then f.pair / 16 else f.pair

def node (f : PathFields) := if 128 ≤ f.tag then Packing.node f.pair else f.last

def canonical (f : PathFields) : Bool := 128 ≤ f.tag || 15 ≤ f.pair || !Packing.regOrWitness f.last

theorem decode (f : PathFields) (b : UInt8) (fam : b.toNat/16 = 7) :
    Packing.operands b f.wire =
      if f.canonical ∧ (128 ≤ f.tag → f.index < 15)
      then some (b,[f.pre,f.index,f.mode,f.widths,f.node]) else none := by
  have other : b ≠ 0x54 := by rintro rfl; contradiction
  unfold Packing.operands
  rw [if_neg other, fam]
  by_cases short : 128 ≤ f.tag
  · simp only [wire, canonical, index, node, pre, short, ↓reduceIte, decide_true, Bool.true_or,
      true_and, true_implies]
    change (do
      let xs ← (do guard (f.pair / 16 < 15);
                     pure [f.tag%128, f.pair/16,f.mode,f.widths,Packing.node f.pair] : Option Bytes)
      pure (b,xs)) = _
    unfold guard
    split <;> rfl
  have raw : f.pre = f.tag :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      ¬ 128 ≤ x → x % 128 = x by decide +kernel) f.tag.toFin short
  simp only [wire, canonical, index, node, raw, short, ↓reduceIte, decide_false, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq, false_implies, and_true]
  change (do
    let xs ← (do guard (f.pair ≥ 15 ∨ !Packing.regOrWitness f.last);
                   pure [f.tag,f.pair,f.mode,f.widths,f.last] : Option Bytes)
    pure (b,xs)) = _
  simp [guard]
  split <;> rfl

end PathFields

structure ChainFields where
  tag : UInt8
  digit : UInt8
  stop : UInt8
  widths : UInt8
  last : UInt8

namespace ChainFields

def wire (f : ChainFields) : Bytes :=
  f.tag :: f.digit :: f.stop :: f.widths :: (if shortChain f.tag then [] else [f.last])

def seed (f : ChainFields) := if shortChain f.tag then Packing.node f.tag else f.tag
def count (f : ChainFields) := if shortChain f.tag then f.tag / 16 % 8 else f.last
def canonical (f : ChainFields) : Bool := shortChain f.tag || 7 ≤ f.last || !Packing.regOrWitness f.tag

theorem decode (f : ChainFields) (tags : Bytes) :
    Opcode.chain.operands (f.wire ++ tags) =
      if f.canonical then some (f.seed::f.digit::f.stop::f.widths::f.count::tags) else none := by
  by_cases short : shortChain f.tag
  · simp [wire, seed, count, canonical, Opcode.operands,short]
  simp only [wire, seed, count, canonical, short, Bool.false_or, List.cons_append,
    Bool.or_eq_true, decide_eq_true_eq]
  simp [Opcode.operands, short, guard]
  split <;> rfl

end ChainFields

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
