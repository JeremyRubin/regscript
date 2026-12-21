import RegScript.CSource.Site.Decode
import RegScript.CSource.Walk.Code

namespace RegScript.CSource.SignatureSite
open RestrictedC.Verifier.Walk (signatureSite importedSignatureSite signature_site_source)

set_option maxRecDepth 16384

theorem read_iff (t : Tree) : Clang.read t = Dispatch.lookup "signature_site" ↔
    t = importedSignatureSite := by
  rw [signature_site_source]
  exact Dispatch.generator_iff (Walk.generated signatureSite ⟨5,by decide⟩ rfl) t

theorem selected_ok : (Dispatch.lookup "signature_site").bind decode = some plan := by
  rw [← (read_iff _).mpr rfl,signature_site_source,round_trip]

def selected := ((Dispatch.lookup "signature_site").bind decode).get (Option.isSome_of_eq_some selected_ok)

theorem selected_eq : selected = plan := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.SignatureSite
