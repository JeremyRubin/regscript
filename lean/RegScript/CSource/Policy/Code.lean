import RegScript.CSource.Dispatch.Lookup

namespace RegScript.CSource.PolicyCode
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384

theorem included : Release.policy ⊆ Release.imports := by
  intro x here
  exact List.mem_append_left _ (List.mem_append_right _ here)

/-- Use the imported record as executable input. Its source must
parse to that record and global lookup must select the same body. -/
def selected (name : String) (i : Fin Release.policy.length)
    (named : name = (Release.policy.get i).program.name) :
    { p : Program // Clang.read (Release.policy.get i).source = some p ∧
      Dispatch.lookup name = some p } := by
  have mem := List.get_mem Release.policy i
  refine ⟨(Release.policy.get i).program,Release.policy_read _ mem,?_⟩
  rw [named]
  exact Dispatch.lookup_import (included mem)

def putBool := selected "put_bool" ⟨2,by decide⟩ rfl
def writeWord := selected "write_word" ⟨5,by decide⟩ rfl
def productHigh := selected "product_high" ⟨7,by decide⟩ rfl
def numericOperand := selected "numeric_operand" ⟨8,by decide⟩ rfl
def arithmetic := selected "arithmetic" ⟨9,by decide⟩ rfl

end RegScript.CSource.PolicyCode
