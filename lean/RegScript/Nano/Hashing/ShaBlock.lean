import Lean.Data.RArray
import RegScript.Hash
import RegScript.Sha256CoreMap
import RegScript.Nano.Control.Call

namespace RegScript.NanoBase.ShaBlock
open Std.Tactic.BVDecide

abbrev Word := BVExpr 32
abbrev Inputs := Fin 24 → UInt32

/-- Fold constants before interning symbolic nodes. Repeated tagged hash
prefixes would otherwise construct equal but separately allocated SHA
trees, making structural cache equality expand their shared subtrees. -/
private def bin (x : Word) (op : BVBinOp) (y : Word) : Word :=
  match x, y with
  | .const a, .const b => .const (op.eval a b)
  | _, _ => .bin x op y

private def inv (x : Word) : Word :=
  match x with
  | .const a => .const (~~~a)
  | _ => .un .not x

private def right (x : Word) (n : UInt32) : Word :=
  let k := n.toBitVec % 32
  match x with
  | .const a => .const (a >>> k)
  | _ => .shiftRight x (.const k)

private def left (x : Word) (n : UInt32) : Word :=
  let k := n.toBitVec % 32
  match x with
  | .const a => .const (a <<< k)
  | _ => .shiftLeft x (.const k)

private theorem eval_bin (a : BVExpr.Assignment) (x y : Word) (op : BVBinOp) :
    (bin x op y).eval a = op.eval (x.eval a) (y.eval a) := by unfold bin; split <;> rfl
private theorem eval_inv (a : BVExpr.Assignment) (x : Word) :
    (inv x).eval a = ~~~(x.eval a) := by unfold inv; split <;> rfl
private theorem eval_right (a : BVExpr.Assignment) (x : Word) (n : UInt32) :
    (right x n).eval a = (x.eval a) >>> (n.toBitVec % 32) := by unfold right; dsimp only; split <;> rfl
private theorem eval_left (a : BVExpr.Assignment) (x : Word) (n : UInt32) :
    (left x n).eval a = (x.eval a) <<< (n.toBitVec % 32) := by unfold left; dsimp only; split <;> rfl

def ops : Sha256Core.Ops Word := {
  literal := fun x => .const x.toBitVec
  add := fun a b => bin a .add b
  xor := fun a b => bin a .xor b
  choose := fun a b c => bin (bin a .and b) .xor (bin (inv a) .and c)
  majority := fun a b c => bin (bin (bin a .and b) .xor (bin a .and c)) .xor (bin b .and c)
  shift := right
  rotate := fun a n => bin (right a n) .or (left a (32-n)) }

def value (assign : BVExpr.Assignment) (w : Word) : UInt32 := ⟨w.eval assign⟩

theorem preserves (a : BVExpr.Assignment) :
    Sha256Core.Preserves ops (Hash.blockWords Hash.nativeWords) (value a) := by
  constructor <;> intros <;> apply UInt32.toBitVec_inj.mp <;>
    simp only [ops, value, eval_bin, eval_inv, eval_left, eval_right] <;> rfl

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

def join (s : Sha256Core.State Word) : BVExpr 256 :=
  .append s.a (.append s.b (.append s.c (.append s.d (.append s.e
    (.append s.f (.append s.g s.h rfl) rfl) rfl) rfl) rfl) rfl) rfl

def encoding (s : Sha256Core.State UInt32) : BitVec 256 :=
  s.a.toBitVec ++ (s.b.toBitVec ++ (s.c.toBitVec ++ (s.d.toBitVec ++ (s.e.toBitVec ++
    (s.f.toBitVec ++ (s.g.toBitVec ++ s.h.toBitVec))))))

theorem join_eq (s : Sha256Core.State Word) (a : BVExpr.Assignment) :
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

/-- A linked compression accepts its twenty-four words from any caller
assignment. This form leaves physical word and byte placement to that caller. -/
theorem call_result (src : Layout n m) (scratch : Layout circuit.size m) (out : Layout 256 m)
    (wire : BVBit → Source n) (f : Frame m) (a : BVExpr.Assignment)
    (off : ∀ i, scratch.localPin (src.pin i)=none) (apart : ∀ i, out.localPin (scratch.pin i)=none)
    (encoded : ∀ b, (wire b).read (src.get f)=a.toAIGAssignment b) :
    ∃ g, run (circuit.call src scratch out wire) f=some g ∧
      (∀ i, out.get g i=(encoding (compression (fun j => value a (.var j.val)))).getLsbD i.val) ∧
      ∀ j, out.localPin j=none → scratch.localPin j=none → g j=f j := by
  obtain ⟨g,ran,output,keep⟩ := Circuit.call_eq expression src scratch out wire f a off apart encoded
  have expr : expression.eval a = encoding (compression (fun j => value a (.var j.val))) := by
    rw [expression,join_eq,(preserves a).block_eq]
    unfold compression
    congr 2
    apply Array.ext
    · simp [message]
    · intro i _ h; simp [message,symbolic]
  exact ⟨g,ran,fun i => (output i).trans (congrArg (fun x : BitVec 256 => x.getLsbD i.val) expr),keep⟩

def compute (x : Inputs) := circuit.compute (assignment x)

theorem compute_eq (x : Inputs) : compute x = encoding (compression x) :=
  (Circuit.compute_eq expression (assignment x)).trans (expression_eq x)

end RegScript.NanoBase.ShaBlock
