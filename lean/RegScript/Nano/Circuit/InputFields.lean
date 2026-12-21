import RegScript.Nano.Hashing.ShaMessage

namespace RegScript.NanoBase.InputFields
open Std.Tactic.BVDecide ShaMessage

/-- All references to one transaction field reuse the same numbered
byte inputs. Prefix sums allocate the exact lengths of ragged fields. -/
def size (widths : Fin count → Nat) := (List.ofFn widths).sum

def field (widths : Fin count → Nat) (i : Fin count) : List ByteExpr :=
  let start := ((List.ofFn widths).take i.val).sum
  ((symbolic (size widths)).drop start).take (widths i)

def bytes (vs : Fin count → Bytes) : Vector UInt8 (size (fun i => (vs i).length)) :=
  ⟨(List.ofFn vs).flatten.toArray, by simp [size, List.length_flatten, List.map_ofFn, Function.comp_def]⟩

private theorem slice (xs : List Bytes) (i : Nat) (hi : i < xs.length) :
    (xs.flatten.drop (((xs.map List.length).take i).sum)).take xs[i].length = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [← List.drop_drop, List.drop_left, ih]

theorem field_eq (vs : Fin count → Bytes) (i : Fin count) :
    (field (fun k => (vs k).length) i).map (byte (assignment (bytes vs))) = vs i := by
  simp only [field, List.map_take, List.map_drop, bytes_eq]
  have h := slice (List.ofFn vs) i.val (by simp)
  change ((List.ofFn vs).flatten.toArray.toList.drop _).take _ = _
  simpa [List.map_ofFn, Function.comp_def] using h

end RegScript.NanoBase.InputFields
