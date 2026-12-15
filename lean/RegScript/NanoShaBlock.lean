import Lean.Data.RArray
import RegScript.Hash
import RegScript.Sha256CoreMap
import RegScript.NanoCircuitWord

namespace RegScript.NanoBase.ShaBlock
open Std.Tactic.BVDecide

abbrev Word := BVExpr 32
abbrev Inputs := Fin 24 → UInt32

private def right (x : Word) (n : UInt32) : Word := .shiftRight x (.const (n.toBitVec % 32))
private def left (x : Word) (n : UInt32) : Word := .shiftLeft x (.const (n.toBitVec % 32))

private def ops : Sha256Core.Ops Word := {
  literal := fun x => .const x.toBitVec
  add := fun a b => .bin a .add b
  xor := fun a b => .bin a .xor b
  choose := fun a b c => .bin (.bin a .and b) .xor (.bin (.un .not a) .and c)
  majority := fun a b c => .bin (.bin (.bin a .and b) .xor (.bin a .and c)) .xor (.bin b .and c)
  shift := right
  rotate := fun a n => .bin (right a n) .or (left a (32-n)) }

private def value (assign : BVExpr.Assignment) (w : Word) : UInt32 := ⟨w.eval assign⟩

private theorem preserves (a : BVExpr.Assignment) :
    Sha256Core.Preserves ops (Hash.blockWords Hash.nativeWords) (value a) := by
  constructor <;> intros <;> rfl

/-- Input words 0..7 are the incoming chaining state. Words 8..23 are
the sixteen big-endian words of the message block. -/
private def initial (v : Fin 24 → α) : Sha256Core.State α :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩

def message (v : Fin 24 → α) : Array α :=
  Array.ofFn fun i : Fin 16 => v ⟨8+i.val, by omega⟩

private def symbolic (i : Fin 24) : Word := .var i.val

private def assignment (x : Inputs) : BVExpr.Assignment :=
  Lean.RArray.ofFn (fun i : Fin 24 => BVExpr.PackedBitVec.mk (x i).toBitVec) (by decide)

private theorem value_var (x : Inputs) (i : Fin 24) : value (assignment x) (symbolic i) = x i := by
  apply UInt32.toBitVec_inj.mp
  change (BVExpr.var i.val : Word).eval _ = _
  simp only [BVExpr.eval_var, assignment, BVExpr.Assignment.get]
  rw [Lean.RArray.get_ofFn (fun j : Fin 24 => BVExpr.PackedBitVec.mk (x j).toBitVec) (by decide) i]
  rfl

private def join (s : Sha256Core.State Word) : BVExpr 256 :=
  .append s.a (.append s.b (.append s.c (.append s.d (.append s.e
    (.append s.f (.append s.g s.h rfl) rfl) rfl) rfl) rfl) rfl) rfl

def encoding (s : Sha256Core.State UInt32) : BitVec 256 :=
  s.a.toBitVec ++ (s.b.toBitVec ++ (s.c.toBitVec ++ (s.d.toBitVec ++ (s.e.toBitVec ++
    (s.f.toBitVec ++ (s.g.toBitVec ++ s.h.toBitVec))))))

private theorem join_eq (s : Sha256Core.State Word) (a : BVExpr.Assignment) :
    (join s).eval a = encoding (s.map (value a)) := rfl

/-- Reused round/schedule words are shared expression nodes. Each BVExpr
caches its hash and the bit-blaster memoizes its gate vector. -/
private def expression : BVExpr 256 :=
  join (Sha256Core.block ops (initial symbolic) (message symbolic))

def compression (x : Inputs) : Sha256Core.State UInt32 :=
  Sha256Core.block (Hash.blockWords Hash.nativeWords) (initial x) (message x)

private theorem expression_eq (x : Inputs) :
    expression.eval (assignment x) = encoding (compression x) := by
  rw [expression, join_eq, (preserves _).block_eq]
  have state : (initial symbolic).map (value (assignment x)) = initial x := by
    simp only [initial, Sha256Core.State.map, value_var]
  have words : (message symbolic).map (value (assignment x)) = message x := by
    apply Array.ext
    · simp [message]
    · intro i h₁ h₂
      simp [message, value_var]
  rw [state, words]
  rfl

def circuit : Circuit.WordProgram 256 := Circuit.wordProgram expression

/-- The emitted bit-register body refines the release compression for
all 768 input bits. Output words are ordered a through h, MSB first. -/
theorem circuit_eq (x : Inputs) :
    (run circuit.body (circuit.input (assignment x))).map circuit.read =
      some (encoding (compression x)) := by
  exact (Circuit.wordProgram_eq expression (assignment x)).trans (congrArg some (expression_eq x))

def compute (x : Inputs) := circuit.compute (assignment x)

theorem compute_eq (x : Inputs) : compute x = encoding (compression x) :=
  (Circuit.compute_eq expression (assignment x)).trans (expression_eq x)

end RegScript.NanoBase.ShaBlock
