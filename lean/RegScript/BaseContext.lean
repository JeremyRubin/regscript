/-! Executable bit-register contexts for the proposed RegScript Base.
A context receives its inputs in a fixed frame. The caller chooses its
output registers. Literals, indices and loop bounds belong to the context.
Failure discards the private frame. -/
namespace RegScript.BaseContext

abbrev Frame (n : Nat) := Fin n → Bool

inductive Body (n : Nat) where
  | skip
  | reject
  | literal (dst : Fin n) (value : Bool)
  | nand (dst left right : Fin n)
  | seq (first second : Body n)
  | branch (test : Fin n) (yes no : Body n)
  | repeatN (count : Nat) (body : Body n)

def run (code : Body n) (s : Frame n) : Option (Frame n) :=
  match code with
  | .skip => some s
  | .reject => none
  | .literal dst value => some (fun i => if i = dst then value else s i)
  | .nand dst a b =>
    some (fun i => if i = dst then !(s a && s b) else s i)
  | .seq a b => (run a s).bind (run b)
  | .branch test yes no => if s test then run yes s else run no s
  | .repeatN count body => count.foldM (fun _ _ frame => run body frame) s

/-- Inputs in bits 0 and 1, scratch in 2..4, result in 5. -/
def xorBit : Body 6 :=
  .seq (.nand 2 0 1) (.seq (.nand 3 0 2) (.seq (.nand 4 1 2) (.nand 5 3 4)))

theorem xorBit_result (s : Frame 6) :
    (run xorBit s).map (fun out => out 5) = some (xor (s 0) (s 1)) := by
  cases h₀ : s 0 <;> cases h₁ : s 1 <;> simp [xorBit, run, h₀, h₁] <;> decide

end RegScript.BaseContext
