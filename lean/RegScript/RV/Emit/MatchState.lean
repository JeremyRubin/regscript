import RegScript.RV.Emit.State
import RegScript.RV.Emit.Service
import RegScript.RV.Match.Native

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Host)

set_option maxRecDepth 8192

/-- Handoff from literal emission to a match on the same output.
The two linked images start at the same address, and the shorter
match image cannot contain an external literal callback. -/
theorem PageState.toMatch {h : Prefix} {sp out lit base start header visitor ctx last left : Nat}
    {initial m : RAM} {old : ByteArray} {ss : List LiteralSource.Segment}
    {host : Host} {visit : Visitor} {ret : Nat}
    (state : PageState h sp out lit base start header visitor ctx last left initial old ss m)
    (valid : Valid host visit ret visitor) :
    RVPagedMatch.OutputState h out base start last visitor ctx initial old.data m := by
  refine ⟨state.init, state.fields.lastUse,
    ⟨state.fields.pointer, state.fields.arg, ?_, fun _ => state.fields.sizeField⟩, state.history⟩
  intro enabled
  have target := valid.target enabled
  have contained : address RVPagedMatch.code.length ≤ address code.length := by
    rw [code_length]
    decide +kernel
  refine ⟨target.fits, target.aligned, ?_⟩
  exact fun hit => target.outside ⟨hit.1, Nat.lt_of_lt_of_le hit.2 contained⟩

end RegScript.RVEmitLiterals
