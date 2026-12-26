import Zstd.Paged.HeaderReady
import Zstd.Paged.HeaderPlain

/-! All four literal kinds share the sequence handoff. Only the fresh
    Huffman branch can invoke an external fill while reading weights. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



theorem entry (setup : Setups) (read : ReadWeightsEq) (fse : Coded.ReadWeights)
    (ranks : Coded.Ranks treeOf) (ctx : Compressed domain u m work)
    (hit : Link.AtPC text domain s fuel 6833 u m) (link : u 1 = address pc)
    (prev : Coded.Previous domain u m work prior) :
    Link.ThroughFills text domain (Outcome domain u m work pc prior) s := by
  by_cases raw : kind (byte u m) ≤ 1
  · exact .done (plain ctx hit link prev raw)
  by_cases tag : kind (byte u m) = 2
  · have run := Coded.freshTree fse ranks ctx hit link tag
    split at run
    · exact .done (.inl ⟨(codedWire prior (by omega : 1 < kind (byte u m))).trans
        (if_pos ‹_›),run⟩)
    obtain ⟨t,h,reach⟩ := run
    exact reach.map (fun _ => fresh setup read ctx tag h)
  exact .done (reuse setup ctx hit link prev (by unfold kind at *; omega))
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
