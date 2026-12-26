import ZstdBlockHeader

/-! Decoder memory at compressed_block entry. Neither prepared
    tables nor fresh state are assumed by the stack layout. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Compressed (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat) : Prop where
  input : Block.Input domain u
  room : 320 ≤ Block.sp u
  stack : Mapped domain 320 (Block.sp u-320)
  frame : u 2 ≤ u 10
  header : Mapped domain 37 (u 10)
  base : readLE m 8 (u 10) = work
  above : u 10+37 ≤ work
  table : Mapped domain 9216 work
  dest : work+9216 ≤ 2^64
  data : u 10+37 ≤ u 11
  separate : work+9216 ≤ u 11 ∨ u 11+u 12 ≤ work
  size : u 12 ≤ 131072
  limit : u 14 ≤ 131072

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
