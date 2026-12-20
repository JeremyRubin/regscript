import RegScript.CSource.Bank.Codec

namespace RegScript.CSource.DeclaredBanks
open RestrictedC

set_option maxRecDepth 4096

def importedValue := cTree! "memory.c" "deque_value" []
def importedStore := cTree! "memory.c" "deque_store" ["-D_FORTIFY_SOURCE=0"]

theorem codec_source : ∃ abi ∈ Codec.targets,
    importedValue = format.valueTree abi.1 ∧ importedStore = format.storeTree abi.1 abi.2 := by
  first
  | exact ⟨(false,.native),by simp [Codec.targets],rfl,rfl⟩
  | exact ⟨(false,.ulong),by simp [Codec.targets],rfl,rfl⟩
  | exact ⟨(true,.native),by simp [Codec.targets],rfl,rfl⟩
  | exact ⟨(true,.uint),by simp [Codec.targets],rfl,rfl⟩

theorem codec_read : Codec.read importedValue importedStore = some format := by
  obtain ⟨abi,supported,load,store⟩ := codec_source
  rw [load,store,Codec.round_trip abi supported]

def codec := (Codec.read importedValue importedStore).get (by rw [codec_read]; rfl)

theorem codec_eq : codec = format := Option.some.inj ((Option.some_get _).trans codec_read)

theorem push_source : cTree! "memory.c" "deque_push" [] = ringProgram.pushTree := rfl
theorem pop_source : cTree! "memory.c" "deque_pop" [] = ringProgram.popTree := rfl
theorem peek_source : cTree! "memory.c" "rs_deque_peek" [] = ringProgram.peekTree := rfl

end RegScript.CSource.DeclaredBanks
