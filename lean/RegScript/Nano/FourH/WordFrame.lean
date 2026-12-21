import RegScript.Nano.Bank.Codec

namespace RegScript.NanoBase.Auth.WordFrame
open Compile BankProgram

abbrev Store (c : Nat) := Frame (rows c * 64)
def word (v : Nat) : Fin 64 → Bool := fun i => v.testBit i.val
def number (xs : Fin 64 → Bool) :=
  (List.finRange 64).reverse.foldl (fun n i => 2*n+(xs i).toNat) 0

theorem number_word (x : Nat) (fit : x < 2^64) : number (word x) = x := by
  have same : (List.finRange 64).reverse.map Fin.val = (List.range 64).reverse := by decide +kernel
  have spec := readRange x 64 0
  rw [←same, List.foldl_map] at spec
  simpa [number, word, Nat.mod_eq_of_lt fit] using spec

def pins (r : Fin (rows c)) := (List.finRange 64).reverse.map (wire r)
theorem address_eq (r : Fin (rows c)) (f : Store c) :
    address (pins r) 0 f = number (view f r) := by simp only [pins, address, number, List.foldl_map, view]

theorem putNat (f : Store c) (r : Fin (rows c)) (n : Nat) :
    eval (.set r (.literal (BitVec.ofNat _ n))) f = some (writeRow f r (word n)) := by
  simp only [eval, writeRow]
  congr 2
  funext row i
  change (if row = r then (BitVec.ofNat 64 n).getLsbD i.val else view f row i) = _
  by_cases eq : row = r <;> simp only [eq, ↓reduceIte, BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and, word]

end RegScript.NanoBase.Auth.WordFrame
