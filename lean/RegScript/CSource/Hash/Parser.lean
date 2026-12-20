import RegScript.CSource.Clang.Check
import RegScript.Verifier.Recovery
import RegScript.Verifier.Helpers

namespace RegScript.CSource.Clang

-- Bound peak memory by checking the parser one function at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

namespace Helpers

private theorem blocks : pricing[0].parsed := by check_clang_read
private theorem vectorWork : pricing[1].parsed := by check_clang_read
private theorem chainWork : pricing[2].parsed := by check_clang_read
private theorem declaredChain : pricing[3].parsed := by check_clang_read
private theorem pathBlocks : pricing[4].parsed := by check_clang_read
private theorem pathWork : pricing[5].parsed := by check_clang_read
private theorem declaredPath : pricing[6].parsed := by check_clang_read

theorem pricing_read : ∀ x ∈ pricing, read x.source = some x.program := by
  simp only [pricing,List.forall_mem_cons]
  exact ⟨blocks,vectorWork,chainWork,declaredChain,pathBlocks,pathWork,declaredPath,by simp⟩

end Helpers

namespace Release

private theorem total : hash[0].parsed := by check_clang_read
private theorem digest : hash[1].parsed := by check_clang_read
private theorem vector : hash[2].parsed := by check_clang_read
private theorem readInteger : hash[3].parsed := by check_clang_read
private theorem putBe : hash[4].parsed := by check_clang_read
private theorem portable : hash[5].parsed := by check_clang_read
private theorem chain : hash[6].parsed := by check_clang_read
private theorem path : hash[7].parsed := by check_clang_read
private theorem dispatch : hash[8].parsed := by check_clang_read
private theorem policyHash : hash[9].parsed := by check_clang_read

/-- Check both sets of imports from hash.c, including the helpers
whose generators use the separate pricing language. -/
theorem hash_read : ∀ x ∈ Helpers.pricing ++ hash, read x.source = some x.program := by
  refine List.forall_mem_append.mpr ⟨Helpers.pricing_read,?_⟩
  simp only [hash,List.forall_mem_cons]
  exact ⟨total,digest,vector,readInteger,putBe,portable,chain,path,dispatch,policyHash,by simp⟩

end Release
end RegScript.CSource.Clang
