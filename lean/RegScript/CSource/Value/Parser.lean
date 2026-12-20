import RegScript.CSource.Value.SighashRecovery

namespace RegScript.CSource.Clang.Release

-- Reducing one function at a time keeps the parser's intermediate
-- strings local to a single declaration.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def parsed (x : Imported) : Prop := read x.source = some x.program

private theorem field : parsed value[0] := by apply recover <;> rfl
private theorem slice : parsed value[1] := by apply recover <;> rfl
private theorem digits : parsed value[2] := by apply recover <;> rfl
private theorem writeUint : parsed value[3] := by apply recover <;> rfl
private theorem readUint : parsed value[4] := by apply recover <;> rfl
private theorem joinBits : parsed value[5] := by apply recover <;> rfl
private theorem join : parsed value[6] := by apply recover <;> rfl
private theorem sumAbs : parsed value[7] := by apply recover <;> rfl
private theorem verifyEqual : parsed value[8] := by apply recover <;> rfl
private theorem sighash : parsed value[9] := by
  exact Sighash.restored.trans Sighash.release_lookup.symm
private theorem baseOp : parsed value[10] := by apply recover <;> rfl

/-- The kernel evaluates the parser on every values.c tree and
recovers the same record as the elaborator. Expanding membership
here makes adding or removing a handler a proof obligation. -/
theorem value_read : ∀ x ∈ value, read x.source = some x.program := by
  simp only [value,List.forall_mem_cons]
  exact ⟨field,slice,digits,writeUint,readUint,joinBits,
    join,sumAbs,verifyEqual,sighash,baseOp,by simp⟩

end RegScript.CSource.Clang.Release
