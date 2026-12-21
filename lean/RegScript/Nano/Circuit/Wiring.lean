import RegScript.Nano.Control.Link
import RegScript.Nano.Address

namespace RegScript.NanoBase

/-- A stage can source any pin from its caller, or tie it to a literal. -/
inductive Source (n : Nat) where
  | literal (bit : Bool)
  | pin (i : Fin n)

def Source.read (s : Frame n) : Source n → Bool
  | .literal b => b
  | .pin i => s i

namespace Layout

def load (src : Layout a n) (dst : Layout b n) (fromPin : Fin b → Source a) :
    List (Fin b) → Body n
  | [] => .skip
  | i::is => .seq (match fromPin i with
      | .literal bit => .literal (dst.pin i) bit
      | .pin j => copyBit (dst.pin i) (src.pin j)) (load src dst fromPin is)

private theorem load_eq (src : Layout a n) (dst : Layout b n)
    (fromPin : Fin b → Source a) (apart : ∀ i j, fromPin i = .pin j → dst.localPin (src.pin j) = none)
    (is : List (Fin b)) (f : Frame n) (s : Frame b) :
    run (load src dst fromPin is) (dst.put f s) =
      some (dst.put f fun i => if i ∈ is then (fromPin i).read (src.get f) else s i) := by
  have read (r : Frame b) (i j) (h : fromPin i = .pin j) : dst.put f r (src.pin j) = src.get f j := by
    simp [put,apart i j h,get]
  induction is generalizing s with
  | nil => simp [load, run]
  | cons i is ih =>
    let bit := (fromPin i).read (src.get f)
    have step :
        run (match fromPin i with
          | .literal val => .literal (dst.pin i) val
          | .pin j => copyBit (dst.pin i) (src.pin j)) (dst.put f s) =
        some (dst.put f (fun k => if k = i then bit else s k)) := by
      cases h : fromPin i with
      | literal val => simp [run, bit, h, Source.read, dst.write]
      | pin j => simp [copyBit_eq, read _ i j h, bit, h, Source.read, dst.write]
    rw [load, run, step, Option.bind_some, ih]
    congr 2
    funext k
    by_cases eq : k = i <;> by_cases old : k ∈ is <;> simp_all [bit]

/-- Source and destination layouts may overlap if the selected input
lanes lie outside the destination. Literal lanes do not read the frame. -/
theorem load_sources (src : Layout a n) (dst : Layout b n) (fromPin : Fin b → Source a)
    (apart : ∀ i j, fromPin i = .pin j → dst.localPin (src.pin j) = none) (f : Frame n) :
    run (load src dst fromPin (List.finRange b)) f =
      some (dst.put f (fun i => (fromPin i).read (src.get f))) := by
  simpa only [put_get, List.mem_finRange, ite_true] using
    load_eq src dst fromPin apart (List.finRange b) f (dst.get f)

/-- Copy an entire input or output buffer between disjoint layouts.
Aliased source pins are allowed and retain their original values. -/
theorem load_all (src : Layout a n) (dst : Layout b n)
    (apart : ∀ j, dst.localPin (src.pin j) = none) (fromPin : Fin b → Source a) (f : Frame n) :
    run (load src dst fromPin (List.finRange b)) f =
      some (dst.put f (fun i => (fromPin i).read (src.get f))) :=
  load_sources src dst fromPin (fun _ j _ => apart j) f

end Layout
end RegScript.NanoBase
