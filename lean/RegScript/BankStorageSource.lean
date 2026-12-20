import RegScript.DequeTrees

namespace RegScript.CSource.DeclaredBanks
open RestrictedC

set_option maxRecDepth 4096

theorem value_source : ∃ size32,
    cTree! "memory.c" "deque_value" [] = format.valueTree size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

theorem store_source : ∃ size32 name,
    cTree! "memory.c" "deque_store" ["-D_FORTIFY_SOURCE=0"] = format.storeTree size32 name := by
  first
  | exact ⟨false,.native,rfl⟩
  | exact ⟨false,.ulong,rfl⟩
  | exact ⟨true,.native,rfl⟩
  | exact ⟨true,.uint,rfl⟩

theorem push_source : cTree! "memory.c" "deque_push" [] = ringProgram.pushTree := rfl
theorem pop_source : cTree! "memory.c" "deque_pop" [] = ringProgram.popTree := rfl
theorem peek_source : cTree! "memory.c" "rs_deque_peek" [] = ringProgram.peekTree := rfl

end RegScript.CSource.DeclaredBanks
