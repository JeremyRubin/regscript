import RegScript.Verifier.Source.PackedWalk
import RegScript.CSource.Walk.Code
import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.HeaderPredicate
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Walk
open Clang

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem zero_iff (t : Tree) : Clang.read t = Dispatch.lookup "requires_zero_destination" ↔
    t = importedRequiresZeroDestination := by
  rw [requires_zero_destination_source]
  exact Dispatch.generator_iff (Walk.generated requiresZeroDestination ⟨2,by decide⟩ rfl) t

theorem marker_iff (t : Tree) : Clang.read t = Dispatch.lookup "packed_policy" ↔
    t = importedPackedPolicy := by
  rw [packed_policy_source]
  exact Dispatch.generator_iff (Walk.generated packedPolicy ⟨3,by decide⟩ rfl) t

theorem zero_selected :
    Dispatch.lookup "requires_zero_destination" = some Release.walk[2].program :=
  ((zero_iff importedRequiresZeroDestination).mpr rfl).symm.trans
    (Release.walk_read _ (List.getElem_mem (l := Release.walk) (n := 2) (by decide)))

theorem marker_selected :
    Dispatch.lookup "packed_policy" = some Release.walk[3].program :=
  ((marker_iff importedPackedPolicy).mpr rfl).symm.trans
    (Release.walk_read _ (List.getElem_mem (l := Release.walk) (n := 3) (by decide)))

private def labels : Stmt → Option (List String)
  | .label (.enumVal name) nested => return name :: (← labels nested)
  | .ret (.convert .truth "_Bool" (.num 1 "int")) => some []
  | _ => none

private def zeroCases : Program → Option (List String)
  | ⟨"requires_zero_destination","_Bool","static ",[⟨"kind","unsigned int",none,none,false⟩],
      .block [.switch (.load (.param "kind" "unsigned int"))
        (.block [cases,.fallback (.ret (.convert .truth "_Bool" (.num 0 "int")))])]⟩ =>
    labels cases
  | _ => none

elab "policyGuardEnums!" : term => do
  let some cases := zeroCases Release.walk[2].program | throwError "invalid policy destination switch"
  let file ← Lean.getFileName
  let refs ← cases.mapM fun name => do
    return (name,← clangEnum name file "verify.c" #["-D_FORTIFY_SOURCE=0"])
  return Lean.toExpr refs

private def constants : List (String × Nat) := policyGuardEnums!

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

def decodeZero (p : Program) : Option (Nat → Bool) := do
  let values ← (← zeroCases p).mapM fun label => constants.lookup label
  return fun k => values.contains k

def decodeMarker (p : Program) : Option (Nat → Bool) := do
  let .block [_,_,.branch slice _ .absent,.branch product _ .absent,
      .branch bank _ .absent,.branch marker
        (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,_,_] :=
    p.body | none
  let s ← test slice
  let p ← test product
  let b ← test bank
  let m ← test marker
  return fun k => !(s k) && !(p k) && !(b k) && m k

def requiresZero : Nat → Bool :=
  ((Dispatch.lookup "requires_zero_destination").bind decodeZero).get (by rw [zero_selected]; rfl)

def marker : Nat → Bool :=
  ((Dispatch.lookup "packed_policy").bind decodeMarker).get (by rw [marker_selected]; rfl)

theorem zero_eq (kind : UInt8) :
    requiresZero kind.toNat = Wire.CPolicyFrame.requiresZero kind := by
  have parsed : requiresZero = (decodeZero Release.walk[2].program).get (by rfl) := by
    unfold requiresZero
    simp only [zero_selected,Option.bind_some]
  rw [parsed]
  have all : ∀ k : Fin 256, (decodeZero Release.walk[2].program).get (by rfl) k.val =
      Wire.CPolicyFrame.requiresZero k.val.toUInt8 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

theorem marker_eq (k : Nat) : marker k = ReleaseControl.policyMarker k := by
  have parsed : marker = (decodeMarker Release.walk[3].program).get (by rfl) := by
    unfold marker
    simp only [marker_selected,Option.bind_some]
  rw [parsed]
  rfl

end RegScript.CSource.HeaderPredicate
