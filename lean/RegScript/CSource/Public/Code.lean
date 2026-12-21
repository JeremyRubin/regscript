import RegScript.CSource.Walk.Code
import RegScript.CSourceVerifierInput

namespace RegScript.CSource.Public
open RestrictedC.Verifier.Walk (rsVerify rsVerifyPooled importedVerify importedPooled)
open Clang

set_option maxRecDepth 16384

private theorem input_mem : RestrictedC.Verifier.Walk.verifyInput ∈ Release.generators :=
  Walk.generated _ ⟨15,by decide⟩ rfl

private theorem standalone_mem : rsVerify ∈ Release.generators :=
  Walk.generated _ ⟨16,by decide⟩ rfl

private theorem pooled_mem : rsVerifyPooled ∈ Release.generators :=
  Walk.generated _ ⟨17,by decide⟩ rfl

def inputCode := Dispatch.selectedTree _ input_mem
def standaloneCode := Dispatch.selectedTree _ standalone_mem
def pooledCode := Dispatch.selectedTree _ pooled_mem

theorem input_code : inputCode.val = Witness.source := by
  rw [Witness.source_eq]
  exact (Dispatch.generator_iff input_mem _).mp inputCode.property

theorem standalone_code : standaloneCode.val = importedVerify := by
  rw [RestrictedC.Verifier.Walk.rs_verify_source]
  exact (Dispatch.generator_iff standalone_mem _).mp standaloneCode.property

theorem pooled_code : pooledCode.val = importedPooled := by
  rw [RestrictedC.Verifier.Walk.rs_verify_pooled_source]
  exact (Dispatch.generator_iff pooled_mem _).mp pooledCode.property

end RegScript.CSource.Public
