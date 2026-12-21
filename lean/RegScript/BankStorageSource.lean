import RegScript.CSource.Bank.Ring
import RegScript.CSource.Bank.Codec

namespace RegScript.CSource.DeclaredBanks
open RestrictedC

set_option maxRecDepth 4096

def importedValue := cTree! "memory.c" "deque_value" []
def importedStore := cTree! "memory.c" "deque_store" ["-D_FORTIFY_SOURCE=0"]

theorem codec_source : ∃ abi ∈ SizeName.targets,
    importedValue = format.valueTree abi.1 ∧ importedStore = format.storeTree abi.1 abi.2 := by
  first
  | exact ⟨(false,.native),by simp [SizeName.targets],rfl,rfl⟩
  | exact ⟨(false,.ulong),by simp [SizeName.targets],rfl,rfl⟩
  | exact ⟨(true,.native),by simp [SizeName.targets],rfl,rfl⟩
  | exact ⟨(true,.uint),by simp [SizeName.targets],rfl,rfl⟩

theorem codec_read : Codec.read importedValue importedStore = some format := by
  obtain ⟨abi,supported,load,store⟩ := codec_source
  rw [load,store,Codec.round_trip abi supported]

def codec := (Codec.read importedValue importedStore).get (by rw [codec_read]; rfl)

theorem codec_eq : codec = format := Option.some.inj ((Option.some_get _).trans codec_read)

def importedPush := cTree! "memory.c" "deque_push" []
def importedPop := cTree! "memory.c" "deque_pop" []
def importedPeek := cTree! "memory.c" "rs_deque_peek" []

theorem ring_read : RingCode.read importedPush importedPop importedPeek = some ringProgram := by
  have push : importedPush = ringProgram.pushTree := rfl
  have pop : importedPop = ringProgram.popTree := rfl
  have peek : importedPeek = ringProgram.peekTree := rfl
  rw [push,pop,peek,RingCode.round_trip]

def ring := (RingCode.read importedPush importedPop importedPeek).get (by rw [ring_read]; rfl)

theorem ring_eq : ring = ringProgram := Option.some.inj ((Option.some_get _).trans ring_read)

end RegScript.CSource.DeclaredBanks
