import RegScript.DirectoryArity
import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open ReleaseBatch (Effects)

def Named (arities : Bytes) := ∀ b ∈ arities, b.toNat ≤ 15

theorem named_of_parse {program : Bytes} {d : ReleaseDirectory.Directory} {cost : Nat}
    (ok : ReleaseDirectory.parse program = some (d,cost)) : Named (d.arities.map Nat.toUInt8) := by
  intro b h
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp h
  have small := ReleaseDirectory.arity_bound ok n mem
  simp [Nat.toUInt8,Nat.mod_eq_of_lt (by omega : n < 256),small]

variable {x y : Loader σ}

/-- Before consuming argument dest, every pending argument must
have a named register. A sixteenth argument could write the stack. -/
private theorem arguments_named (same : ∀ dest, dest < 15 → x dest = y dest)
    (count : Nat) (wire : Bytes) (n dest : Nat) (fits : dest+n ≤ 15) :
    arguments x count wire n dest = arguments y count wire n dest := by
  induction n generalizing dest with
  | zero => rfl
  | succ n ih =>
    funext r s
    rw [arguments,arguments,same dest (by omega),ih (dest+1) (by omega)]

private theorem visit_named (e : Effects σ) (same : ∀ dest, dest < 15 → x dest = y dest)
    {arities : Bytes} (named : Named arities) (count : Nat) (wire : Bytes) (fuel : Nat) :
    visit e x arities count wire fuel = visit e y arities count wire fuel := by
  induction fuel with
  | zero => funext r s; rfl
  | succ fuel ih =>
    funext r s
    rw [visit,visit]
    apply congrArg (Option.bind (Reader.byte? wire r))
    funext pair
    obtain ⟨id,tail⟩ := pair
    dsimp only
    by_cases stop : id = 255
    · rw [if_pos stop,if_pos stop]
    · rw [if_neg stop,if_neg stop]
      cases selected : arities[id.toNat]? with
      | none => rfl
      | some arity =>
        have fits := named arity (List.mem_iff_getElem?.mpr ⟨id.toNat,selected⟩)
        simp only [bind,Option.bind_some]
        rw [arguments_named same count wire arity.toNat 0 (by omega),ih]

theorem replay_named (e : Effects σ) (same : ∀ dest, dest < 15 → x dest = y dest)
    {arities : Bytes} (named : Named arities) (count : Nat) (wire : Bytes) :
    replay e x arities count wire = replay e y arities count wire := by
  funext s
  simp only [replay,visit_named e same named]

end RegScript.CSource.BatchCursor
