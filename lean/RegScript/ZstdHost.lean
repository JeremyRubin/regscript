import RegScript.Zstd
import RegScript.ReleaseHost

/-! Compact Zstd host service for the resident verifier. The executable
calls the C block decoder after Lean checks the tagged envelope. The
native decoder is an external dependency of this service. -/
namespace RegScript.ZstdHost

@[extern "regscript_zstd_block"]
private opaque block (item : @& ByteArray) (size : USize) : ByteArray

/-- A scheduled spend also requires VM page checks. The resident verifier
must reject such a candidate even if every compression match succeeds. -/
def decode : ReleaseHost.Decoder := fun item physical => do
  let 0x04 :: body := item.data.toList | none
  let header ← Zstd.admit (body.map UInt8.toBitVec) physical
  guard header.tape.isEmpty
  let output := block item header.size.toUSize
  guard (output.size = header.size)
  return output.data.toList

end RegScript.ZstdHost
