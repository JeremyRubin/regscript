import RegScript.Model
import RegScript.CSource.Value.Calls

namespace RegScript.CSource.ValueOperand

def table : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:RsSpan *" [x] => variableRef "parts" "RsSpan[64]" x
  | _ => false

def segments : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, RsSpan *, size_t *)"
        [.node "DeclRefExpr FunctionDecl rs_segments:_Bool (Machine *, Reader *, RsSpan *, size_t *)" []],
      m,r,parts,.node "UnaryOperator &:size_t *" [n]]] =>
    DirectoryLoop.machine m && DirectoryLoop.reader r && table parts && variableRef "count" "size_t" n
  | _ => false

/-- JOIN, HASH and CHAIN sum the segments before checking output
or preimage size. Bound every partial total before that check. -/
theorem fold_length (parts : List Bytes) (n : Nat) :
    parts.foldl (fun a v => a + v.length) n = n + parts.flatten.length := by
  induction parts generalizing n with
  | nil => simp
  | cons v ps ih => simp [ih, Nat.add_assoc]

theorem sum_safe (before after : List Bytes) (count : (before ++ after).length ≤ 64)
    (cells : ∀ b ∈ before ++ after, b.length ≤ 520) :
    before.foldl (fun n v => n + v.length) 0 ≤ 64 * 520 := by
  have bound (xs : List Bytes) (ok : ∀ b ∈ xs, b.length ≤ 520) :
      xs.flatten.length ≤ xs.length * 520 := by
    induction xs with
    | nil => simp
    | cons v ps ih =>
      have first := ok v (by simp)
      have rest := ih (by intro b hb; exact ok b (by simp [hb]))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  have := bound before (by intro b hb; exact cells b (by simp [hb]))
  rw [List.length_append] at count
  rw [fold_length]
  omega

end RegScript.CSource.ValueOperand
