import Zstd.Huffman.Install
import Zstd.Huffman.Streams

/-! The jump and marker checks share the two block rejection
    exits. Their cursor writes stay below the block's saved words. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {b : RAM} {input : ByteArray}

theorem Block.Streams.Keep.fixed (same : Block.Streams.Keep t r)
    (prev : Block.Fixed u t) : Block.Fixed u r := by
  refine ⟨same.stack.trans prev.stack,?_⟩
  intro i quiet other free
  refine (same i ?_).trans (prev.kept i quiet other free)
  simp [volatile] at quiet
  simp [Block.slots] at free
  simp
  omega

theorem Block.Streams.Stable.above (same : Block.Streams.Stable t z b)
    (prev : Block.Fixed u t) (i : Nat) (lo : Block.sp u+744 ≤ i) : b i = z i :=
  same i (.inr (by rw [prev.stack]; omega))

theorem CodedFrame.streamReject (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (fixed : Block.Fixed u t) (callers : Block.Callers v u (frameRAM v a) z)
    (fail : Block.Streams.Reject text domain s ZstdPC.block t z) :
    DirectFailure domain v pc s := by
  obtain ⟨k,r,b,same,stable,done⟩ := fail
  have hold := ctx.keep h callers (stable.above fixed)
  rcases done with stop | ⟨zero,stop⟩
  · exact ctx.reject h link (same.fixed fixed) hold stop
  exact ctx.returnZero h link (same.fixed fixed) hold zero stop


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
