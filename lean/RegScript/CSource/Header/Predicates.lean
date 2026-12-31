import RegScript.CSource.Header.Arms
import RegScript.CSource.Walk.Code
import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.HeaderPredicate
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Walk
open Clang

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem marker_iff (t : Tree) : Clang.read t = Dispatch.lookup "packed_policy" ↔
    t = importedPackedPolicy := by
  rw [packed_policy_source]
  exact Dispatch.generator_iff (Walk.generated packedPolicy ⟨2,by decide⟩ rfl) t

theorem marker_selected :
    Dispatch.lookup "packed_policy" = some Release.walk[2].program :=
  ((marker_iff importedPackedPolicy).mpr rfl).symm.trans
    (Release.walk_read _ (List.getElem_mem (l := Release.walk) (n := 2) (by decide)))

private def test : Expr → Option (Nat → Bool)
  | .op "||" "int" x y => do
    let a ← test x
    let b ← test y
    return fun k => a k || b k
  | .op "&&" "int" x y => do
    let a ← test x
    let b ← test y
    return fun k => a k && b k
  | .op op "int" (.convert .integral "int" (.load (.var "kind" "uint8_t")))
      (.num value "int") => do
    match op with
    | "==" => return fun k => decide (k = value)
    | ">=" => return fun k => decide (value ≤ k)
    | "<=" => return fun k => decide (k ≤ value)
    | _ => none
  | _ => none

def assigned : Nat → Bool := (test HeaderArms.arms.policyKind).get (by rfl)

/-- The imported TXGET and PATH TAPBRANCH test returns before any
reserved-range check in both scan and execution mode. -/
theorem assigned_eq (k : Nat) : assigned k = (decide (k = 0x30) || decide (k = 0x32)) := by rfl

/-- Project the shared fallback. The caller must check assigned first. -/
def decodeMarker (p : Program) : Option (Nat → Bool) := do
  let .block [_,_,_,.branch slice _ .absent,.branch product _ .absent,
      .branch bank _ .absent,.branch marker
        (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,_,_] :=
    p.body | none
  let s ← test slice
  let p ← test product
  let b ← test bank
  let m ← test marker
  return fun k => !(s k) && !(p k) && !(b k) && m k

def marker : Nat → Bool :=
  ((Dispatch.lookup "packed_policy").bind decodeMarker).get (by rw [marker_selected]; rfl)

theorem marker_eq (k : Nat) : marker k = ReleaseControl.policyMarker k := by
  have parsed : marker = (decodeMarker Release.walk[2].program).get (by rfl) := by
    unfold marker
    simp only [marker_selected,Option.bind_some]
  rw [parsed]
  rfl

theorem assigned_precedes_marker :
    (!(assigned 0x30) && marker 0x30) = false ∧
    (!(assigned 0x32) && marker 0x32) = false := by
  constructor <;> rfl

end RegScript.CSource.HeaderPredicate
