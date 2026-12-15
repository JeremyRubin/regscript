import RegScript.NanoShaMessage

namespace RegScript.NanoBase.Preimage
open Std.Tactic.BVDecide ShaMessage

/-- A signature preimage interleaves raw transaction fields, protocol
constants and subhashes. Replacing fields by their lengths describes
the complete circuit without retaining any transaction byte values. -/
inductive Plan (Field : Type) where
  | field (value : Field)
  | literal (xs : Bytes)
  | append (x y : Plan Field)
  | hash (payload : Plan Field)

abbrev Message := Plan Bytes
abbrev Layout := Plan Nat

def layout : Message → Layout
  | .field xs => .field xs.length
  | .literal xs => .literal xs
  | .append x y => .append (layout x) (layout y)
  | .hash x => .hash (layout x)

def width : Layout → Nat
  | .field n => n
  | .literal _ => 0
  | .append x y => width x + width y
  | .hash x => width x

def inputs : Message → Bytes
  | .field xs => xs
  | .literal _ => []
  | .append x y => inputs x ++ inputs y
  | .hash x => inputs x

theorem width_layout (m : Message) : width (layout m) = (inputs m).length := by
  induction m <;> simp_all [width, layout, inputs]

def denote : Message → Bytes
  | .field xs | .literal xs => xs
  | .append x y => denote x ++ denote y
  | .hash x => Hash.sha256 (denote x)

private def wires : Layout → List ByteExpr → List ByteExpr
  | .field n, xs => xs.take n
  | .literal cs, _ => cs.map ShaMessage.literal
  | .append x y, xs => wires x xs ++ wires y (xs.drop (width x))
  | .hash p, xs => digestExpr (wires p xs)

private theorem wires_eq (m : Message) (xs : List ByteExpr) (a : BVExpr.Assignment)
    (tail : Bytes) (binds : xs.map (byte a) = inputs m ++ tail) :
    (wires (layout m) xs).map (byte a) = denote m := by
  induction m generalizing xs tail with
  | field v => simp [layout, wires, List.map_take, binds, inputs, denote]
  | literal v => simp [layout, wires, List.map_map, Function.comp_def, byte, ShaMessage.literal, denote]
  | append x y hx hy =>
    simp only [inputs, List.append_assoc] at binds
    have last : (xs.drop (width (layout x))).map (byte a) = inputs y ++ tail := by
      rw [List.map_drop, width_layout, binds, List.drop_left]
    simp only [layout, wires, List.map_append, hx _ _ binds, hy _ _ last, denote]
  | hash x h =>
    rw [layout, wires, digestExpr_eq, h _ _ binds, denote]

private def expression (p : Layout) := hashExpr (wires p (symbolic (width p)))

def circuit (p : Layout) := Circuit.wordProgram (expression p)

private def arguments (m : Message) : Vector UInt8 (width (layout m)) :=
  ⟨(inputs m).toArray, by simp [width_layout]⟩

private theorem expression_eq (m : Message) :
    decode ((expression (layout m)).eval (assignment (arguments m))) = Hash.sha256 (denote m) := by
  rw [expression, hashExpr_eq, wires_eq m _ _ []]
  simp [bytes_eq, arguments]

/-- A single 256-output bit program includes every inner and outer hash.
The input frame is the raw fields concatenated in layout order. -/
theorem circuit_eq (m : Message) :
    let p := circuit (layout m)
    (run p.body (p.input (assignment (arguments m)))).map (fun f => decode (p.read f)) =
      some (Hash.sha256 (denote m)) := by
  have h := Circuit.wordProgram_eq (expression (layout m)) (assignment (arguments m))
  let p := circuit (layout m)
  change (run p.body (p.input _)).map (fun f => decode (p.read f)) = _
  change (run p.body (p.input (assignment (arguments m)))).map p.read = _ at h
  rw [← Function.comp_def (f := decode), ← Option.map_map, h]
  exact congrArg some (expression_eq m)

def compute (m : Message) := decode ((circuit (layout m)).compute (assignment (arguments m)))

theorem compute_eq (m : Message) : compute m = Hash.sha256 (denote m) := by
  unfold compute circuit
  rw [Circuit.compute_eq, expression_eq]

end RegScript.NanoBase.Preimage
