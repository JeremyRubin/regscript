import RegScript.Zstd.Header.Skip

namespace RegScript.Zstd.Header.Fse
open RestrictedC.Verifier (Expr Stmt)
open Prefix (checked)
open ZstdFse (tailSlot)

private def signed (x y : Nat) : Option Int := do
  let n := (x : Int) - (y : Int)
  guard (-32768 ≤ n ∧ n ≤ 32767)
  return n

private def frequency (s : Scope) : Expr → Option Int
  | .cast .integral "int16_t" (.op "-" "int" (.cast .integral "int" x) y) => do
    let n ← checked 31 (← word s x)
    signed n (← word s y)
  | _ => none

private def debit (s : Scope) (h : Header) (r : Nat) (freq : Array Int) (nz : Nat)
    (next : State → Reply) : Stmt → Reply
  | .block [.eval (.update "-=" "unsigned int" "unsigned int"
      (.var "remaining" "unsigned int") delta),
      .eval (.unary "++" "unsigned int" (.var "nonzero" "unsigned int"))] => do
    let mass ← sub r (← word s delta)
    next ⟨h,mass,freq,← checked 32 (nz+1)⟩
  | _ => none

/-- Postincrement stores at the old count. A successful skip extends
the exposed prefix with the untouched zeroes from the initializer. -/
def store (input : ByteArray) (alphabet log r : Nat) (freq : Array Int) (nz : Nat)
    (next : State → Reply) (h : Header) (value : Nat) : List Stmt → Reply
  | [.eval (.op "=" "int16_t" (.index "int16_t"
      (.convert .array "int16_t *" (.var "freq" "int16_t[53]"))
      (.post "++" "unsigned int" (.var "count" "unsigned int"))) x),
      .branch test yes no] => do
    guard (freq.size < 53)
    let scope : Scope := {value := some value}
    let stored := freq.push (← frequency scope x)
    branch scope (debit scope h r stored nz next yes)
      (skip input alphabet log (fun t n =>
        next ⟨t,r,stored ++ Array.replicate (n-stored.size) 0,nz⟩) no h stored.size alphabet) test
  | _ => none

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private theorem step (input : ByteArray) (alphabet log r : Nat) (freq : Array Int) (nz : Nat)
    (next : State → Reply) (h : Header) (v : Nat) :
    store input alphabet log r freq nz next h v effects = (do
      guard (freq.size < 53)
      let f ← (checked 31 v).bind fun n => signed n 1
      let stored := freq.push f
      if v ≠ 1 then
        let n ← (if v = 0 then some 1 else sub v 1)
        let mass ← sub r n
        next ⟨h,mass,stored,← checked 32 (nz+1)⟩
      else
        skip input alphabet log (fun t n =>
          next ⟨t,r,stored ++ Array.replicate (n-stored.size) 0,nz⟩)
          skipping h stored.size alphabet) := by
  rfl

theorem store_eq (input : ByteArray) (alphabet log r : Nat) (freq : Array Int) (nz : Nat)
    (next : State → Reply) (pos v : Nat) (cap : alphabet ≤ 53) (slot : freq.size < alphabet)
    (valid : pos ≤ input.size*8) (room : r ≤ 512) (bounded : v ≤ r+1)
    (enough : v - 1 + tailSlot v ≤ r) (live : nz ≤ freq.size) :
    store input alphabet log r freq nz next (headerAt input pos) v effects =
      let stored := freq.push (Int.ofNat v - 1)
      if v = 1 then
        match zeroRun bitRead input pos alphabet with
        | none => reject (some log)
        | some (k,stop) =>
          if stored.size + k < alphabet then
            next ⟨headerAt input stop,r,stored ++ Array.replicate k 0,nz⟩
          else reject (some log)
      else next ⟨headerAt input pos,r - (v - 1 + tailSlot v),stored,nz+1⟩ := by
  have index : freq.size < 53 := by omega
  have cast : checked 31 v = some v := if_pos (by omega)
  have word : signed v 1 = some (Int.ofNat v - 1) := by
    simp [signed,guard,show -32768 ≤ (v : Int) - 1 by omega,show (v : Int) - 1 ≤ 32767 by omega]
  have inc : checked 32 (nz+1) = some (nz+1) := if_pos (by omega)
  rw [step,cast,Option.bind_some,word]
  simp only [guard,index,if_true,bind,pure,Option.bind_some]
  by_cases zero : v = 1
  · rw [if_neg (by omega : ¬ v ≠ 1),if_pos zero]
    rw [skip_eq input alphabet log _ pos _ alphabet cap valid
      (by rw [Array.size_push]; omega) (by omega) (by omega)]
    cases zeroRun bitRead input pos alphabet with
    | none => rfl
    | some pair =>
      obtain ⟨k,stop⟩ := pair
      simp
  · rw [if_pos zero,if_neg zero,inc]
    have delta : (if v = 0 then some 1 else sub v 1) = some (v - 1 + tailSlot v) := by
      by_cases rare : v = 0
      · simp [rare,tailSlot]
      · simp [rare,tailSlot,sub,guard,show 1 ≤ v by omega]
    rw [delta]
    simp [sub,guard,enough]

end RegScript.Zstd.Header.Fse
