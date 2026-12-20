import RegScript.CSource.Clang.Check
import RegScript.CSource.Value.SighashRecovery

namespace RegScript.CSource.Clang.Release

-- Reducing one function at a time keeps the parser's intermediate
-- strings local to a single declaration.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem field : value[0].parsed := by check_clang_read
private theorem slice : value[1].parsed := by check_clang_read
private theorem digits : value[2].parsed := by check_clang_read
private theorem writeUint : value[3].parsed := by check_clang_read
private theorem readUint : value[4].parsed := by check_clang_read
private theorem joinBits : value[5].parsed := by check_clang_read
private theorem join : value[6].parsed := by check_clang_read
private theorem sumAbs : value[7].parsed := by check_clang_read
private theorem verifyEqual : value[8].parsed := by check_clang_read
private theorem sighash : value[9].parsed := by
  exact Sighash.restored.trans Sighash.release_lookup.symm
private theorem baseOp : value[10].parsed := by check_clang_read

/-- The kernel evaluates the parser on every values.c tree and
recovers the same record as the elaborator. Expanding membership
here makes adding or removing a handler a proof obligation. -/
theorem value_read : ∀ x ∈ value, read x.source = some x.program := by
  simp only [value,List.forall_mem_cons]
  exact ⟨field,slice,digits,writeUint,readUint,joinBits,
    join,sumAbs,verifyEqual,sighash,baseOp,by simp⟩

end RegScript.CSource.Clang.Release
