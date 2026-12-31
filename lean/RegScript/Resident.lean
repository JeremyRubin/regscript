import RegScript.ZstdHost
import RegScript.ActivePaths
import RegScript.Nano.Verifier
import RegScript.Nano.Raw.Packed

/-! Resident entry points for the verification CLI and timing driver. -/
namespace RegScript.Resident

abbrev Verify := (tx : Host.Tx) → UInt32 → List Bytes → ReleaseHost.Paths tx →
  UInt32 → PooledEntry.Observation

abbrev base : Verify := BaseMode.active ZstdHost.decode
abbrev nanoHash : Verify := BaseMode.activeNanoHash ZstdHost.decode
abbrev nanoFrame : Verify := BaseMode.activeNanoFrame ZstdHost.decode
abbrev nano : Verify := NanoBase.active ZstdHost.decode

abbrev packed : Verify := NanoBase.RawSpend.Active.Packed.verify ZstdHost.decode
abbrev scalar : Verify := NanoBase.RawSpend.Active.verify ZstdHost.decode

end RegScript.Resident
