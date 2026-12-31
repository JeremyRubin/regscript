import Link.Memory
import Zstd.Resident.Prefix
import Zstd.Build.Direct
import ZstdMismatch

/-! For arbitrary caller bytes, failure to split off the expected
    CompactSize and a valid payload span is a linked return of false.
    Only the two outer stack frames and the input bytes are needed. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)
open Verifier

noncomputable section

set_option maxRecDepth 8192

theorem zstdResidentReject {domain : Nat → Prop} {s : Cpu} {v : Registers}
    {m : RAM} {pc : Nat} {input : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : DirectEntry domain v) (source : Source domain v m input)
    (bad : ¬ ResidentPrefix (v 14) input) :
    Link.ThroughMemory text domain (DirectFailure domain v pc) s := by
  have invalid : prefixResult (v 11) input ≠ v 14 := by
    by_cases empty : v 11 = 0
    · rw [prefixResult,if_pos empty]
      exact Ne.symm h.size
    exact mt (residentPrefix_iff h.small h.size empty).mp bad
  apply (zstdMismatch entry ram link h source invalid).memory.map
  rintro back ⟨_,r,_,same,status,done⟩
  exact ⟨_,r,_,same,status,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
