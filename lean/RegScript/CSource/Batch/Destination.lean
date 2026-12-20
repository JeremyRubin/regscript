import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open ReleaseBatch (Effects)

def Named (arities : Bytes) := ∀ b ∈ arities, b.toNat ≤ 15

variable {x y : Loader σ}

/-- Before consuming argument dest, every pending argument must
have a named register. A sixteenth argument could write the stack. -/
private theorem arguments_named (same : ∀ dest, dest < 15 → x dest = y dest)
    (count : Nat) (wire : Bytes) (n dest : Nat) (fits : dest+n ≤ 15) :
    arguments x count wire n dest = arguments y count wire n dest := by
  induction n generalizing dest with
  | zero => rfl
  | succ n ih =>
    funext r m s
    rw [arguments,arguments,same dest (by omega),ih (dest+1) (by omega)]

private theorem visit_named (e : Effects σ) (same : ∀ dest, dest < 15 → x dest = y dest)
    {arities : Bytes} (named : Named arities) (count : Nat) (wire : Bytes) (ord fuel : Nat) :
    visit e x arities count wire ord fuel = visit e y arities count wire ord fuel := by
  induction fuel with
  | zero =>
    funext r m s
    by_cases done : r.pos ≥ r.len <;> simp [visit,done]
  | succ fuel ih =>
    funext r m s
    rw [visit,visit]
    split
    · rfl
    cases Reader.word? wire r with
    | none => rfl
    | some pair =>
      obtain ⟨id,tail⟩ := pair
      simp only [bind,Option.bind_some]
      cases selected : arities[id]? with
      | none => rfl
      | some arity =>
        have fits := named arity (List.mem_iff_getElem?.mpr ⟨id,selected⟩)
        simp only [Option.bind_some,arguments_named same count wire arity.toNat 0 (by omega),ih]

theorem replay_named (e : Effects σ) (same : ∀ dest, dest < 15 → x dest = y dest)
    (p : CellWrite.Pointer) {arities : Bytes} (named : Named arities)
    (count : Nat) (wire : Bytes) (visits : Nat) :
    replay e x p arities count wire visits = replay e y p arities count wire visits := by
  funext m s
  simp only [replay,visit_named e same named]

end RegScript.CSource.BatchCursor
