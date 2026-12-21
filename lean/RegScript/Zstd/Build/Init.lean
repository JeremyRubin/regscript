import RegScript.Zstd.Build.Program

namespace RegScript.Zstd.BuildFse
open RestrictedC.Verifier (Stmt)
open Prefix (checked)

/-- The initialized part of table is a contiguous suffix starting
at high. The initialized part of next is the prefix of length count. -/
structure Initial where
  high : Nat
  tail : List Nat
  next : List Nat

private def assign (s high : Nat) (f : Int) : Stmt → Option (Nat × List Nat × Nat)
  | .block [.branch (.op "==" "int" (.convert .integral "int" x)
      (.unary "-" "int" (.num sentinel "int"))) store .absent,
      .eval (.op "=" "uint16_t" (.index "uint16_t" (.convert .array "uint16_t *"
        (.var "next" "uint16_t[53]")) (.load (.var "s" "unsigned int")))
        (.convert .integral "uint16_t" (.cond "int" (.op "<" "int"
          (.convert .integral "int" y) (.num 0 "int")) (.num initial "int")
          (.convert .integral "int" (.cast .integral "uint16_t" z)))))] => do
    guard (frequency x && frequency y && frequency z)
    let .unary "--" "unsigned int" (.var "high" "unsigned int") ← storeSymbol store | none
    guard (s < 53 ∧ -32768 ≤ f ∧ f < 32768)
    let (pos,write) ← (if f = -(sentinel : Int) then do
      guard (0 < high)
      pure (high-1,[← checked 8 s])
    else pure (high,[]))
    let counter ← checked 16 (if f < 0 then initial else f.toNat)
    return (pos,write,counter)
  | _ => none

/-- Iterate in increasing s. The decrement precedes the store, so a
later rare symbol goes immediately before the previously written suffix. -/
def prepare (body : Stmt) (s high : Nat) : List Int → Option Initial
  | [] => some ⟨high,[],[]⟩
  | f :: fs => do
    let (pos,write,counter) ← assign s high f body
    let rest ← prepare body (s+1) pos fs
    return ⟨rest.high,rest.tail ++ write,counter :: rest.next⟩

private theorem assign_eq {s high : Nat} {f : Int}
    (slot : s < 53) (lo : -1 ≤ f) (hi : f ≤ 512) (room : f = -1 → 0 < high) :
    assign s high f code.init =
      some (if f = -1 then high-1 else high, if f = -1 then [s] else [], f.natAbs) := by
  change (do
    guard (s < 53 ∧ -32768 ≤ f ∧ f < 32768)
    let (pos,write) ← (if f = -1 then do
      guard (0 < high)
      pure (high-1,[← checked 8 s])
    else pure (high,[]))
    let counter ← checked 16 (if f < 0 then 1 else f.toNat)
    return (pos,write,counter)) = _
  have small : s < 2^8 := by omega
  have fits : -32768 ≤ f ∧ f < 32768 := by omega
  have mag : (if f < 0 then 1 else f.toNat) = f.natAbs := by split <;> omega
  have narrow : f.natAbs < 2^16 := by omega
  by_cases low : f = -1
  · simp [guard,checked,slot,low,room low,small]
  · simp [guard,checked,fits,slot,mag,narrow,low]

theorem prepare_eq {s high : Nat} {freq : List Int} {size : Nat}
    (cap : s + freq.length ≤ 53) (range : Fits freq size) (limit : size ≤ 512)
    (room : (rare freq s).length ≤ high) :
    prepare code.init s high freq =
      some ⟨high - (rare freq s).length,rare freq s,freq.map Int.natAbs⟩ := by
  induction freq generalizing s high with
  | nil => simp [prepare,rare]
  | cons f fs ih =>
    have ⟨lo,hi⟩ := range f (by simp)
    have tail : Fits fs size := fun x h => range x (List.mem_cons_of_mem f h)
    have rareStep : rare (f :: fs) s = rare fs (s+1) ++ if f = -1 then [s] else [] := by
      by_cases low : f = -1 <;> simp [rare,low]
    rw [rareStep,List.length_append] at room
    rw [prepare,assign_eq (by simp at cap; omega) lo (by omega)
      (by intro low; simp [low] at room; omega),rareStep]
    have fit : s+1 + fs.length ≤ 53 := by simp at cap; omega
    by_cases low : f = -1
    · simp only [low,↓reduceIte,List.length_singleton] at room ⊢
      simp [ih fit tail (by omega : (rare fs (s+1)).length ≤ high-1)]
      omega
    · simp only [low,↓reduceIte,List.length_nil] at room ⊢
      simp [ih fit tail (by omega : (rare fs (s+1)).length ≤ high)]

end RegScript.Zstd.BuildFse
