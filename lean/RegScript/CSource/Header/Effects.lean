import RegScript.Verifier.Source.PackedWalk
import RegScript.CSourceFrontend
import RegScript.ReleaseEffectFields

namespace RegScript.CSource.HeaderEffects
open RestrictedC.Verifier (Program Expr)
open RestrictedC.Verifier.Walk

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def number : String → Option Nat
  | "P_VERIFY" => some (cEnumValue! "P_VERIFY")
  | "P_LOADCURVE" => some (cEnumValue! "P_LOADCURVE")
  | "P_ABS_HEIGHT" => some (cEnumValue! "P_ABS_HEIGHT")
  | "P_REL_BLOCKS" => some (cEnumValue! "P_REL_BLOCKS")
  | "P_ABS_TIME" => some (cEnumValue! "P_ABS_TIME")
  | "P_REL_TIME512" => some (cEnumValue! "P_REL_TIME512")
  | "P_RES1" => some (cEnumValue! "P_RES1")
  | "P_RES2" => some (cEnumValue! "P_RES2")
  | _ => none

private def entry : Expr → Option (List (String × Nat))
  | .zero "const uint8_t" => some []
  | .designator key (.convert .integral "uint8_t" (.enumVal name)) => do
    return [(key, ← number name)]
  | _ => none

/-- Retain the designated indices, including gaps in the C table. -/
def extract : Program → Option (List (String × Nat))
  | ⟨"packed_control",_,_,_,.block [_,_,_,_,.declare [⟨"effects","const uint8_t[16]",
      some (.init "const uint8_t[16]" [.filling xs]),some "16",true⟩],_,_,_,_]⟩ =>
      (xs.mapM entry).map List.flatten
  | _ => none

def table : List (String × Nat) :=
  [("[2]",19),("[5]",35),("[6]",17),("[7]",18),("[8]",28),("[9]",29),("[10]",30),("[11]",31)]

theorem imported : importedPackedControl = packedControl.tree false ∧
    extract packedControl = some table :=
  ⟨packed_control_source,rfl⟩

def kind (header : UInt8) : Option UInt8 :=
  if header.toNat / 16 = 5 then (table.lookup s!"[{header.toNat%16}]").map Nat.toUInt8 else none

theorem kind_eq (header : UInt8) : kind header = ReleaseEffectFields.kind header := by
  have all : ∀ j : Fin 256, kind j.val.toUInt8 = ReleaseEffectFields.kind j.val.toUInt8 := by decide +kernel
  simpa using all ⟨header.toNat,header.toNat_lt⟩

end RegScript.CSource.HeaderEffects
