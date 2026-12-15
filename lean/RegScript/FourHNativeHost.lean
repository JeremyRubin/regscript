import RegScript.ReleaseHost
import RegScript.FourHNativeDecode

namespace RegScript.ReleaseHost

/-- The production transport decoder receives only a candidate that failed
raw authentication. Either presentation uses the original witness size. -/
def nativeDecoder (memory : FourHNative.Memory) : Decoder :=
  fun item physical => FourHNative.nativeDecode item physical memory

theorem nativeDecoder_eq (memory : FourHNative.Memory) :
    nativeDecoder memory = FourHWire.decode :=
  funext fun item => funext fun physical => FourHNative.nativeDecode_eq item physical memory

theorem nativeAuthenticate_eq (memory : FourHNative.Memory) (spent : Host.Output) (items : List Bytes) :
    authenticateWith (nativeDecoder memory) spent items = authenticate spent items := by
  rw [nativeDecoder_eq]

end RegScript.ReleaseHost
