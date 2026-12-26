import Zstd.Huffman.WeightList
import Zstd.Huffman.WeightsState

/-! The FSE reader can modify its own stack, the caller's cursor,
    and the temporary table. It cannot change the sequence suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {x j : Registers} {header : Nat} {ws : List Nat} {b : RAM}

namespace Block

theorem WeightList.fse (desc : WeightHeader t r header (v 10)) (small : header < 128)
    (kept : WeightKept u r m x a) (fin : Weights.Finished domain u r j a b ws) :
    WeightList domain u t j m b ws header (v 10) := by
  have same (i : Nat) (mem : i ∈ [8,9,18,19,20,21,22,23]) : j i = r i := by
    simp at mem
    exact fin.same i (by simp [Weights.Live]; omega) (by omega)
  refine ⟨fin.toFixed,fin.histogram,fin.count,fin.frame.trans (desc.kept 10 (by decide)),
    fin.output.trans (desc.kept 13 (by decide)),fin.limit.trans (desc.kept 14 (by decide)),
    (same 20 (by decide)).trans desc.workspace,?_,(same 22 (by decide)).trans desc.data,
    (same 23 (by decide)).trans desc.remaining,?_,kept.memory fin.histogram.small fin.outside⟩
  · rw [same 21 (by decide),desc.byte]
    exact if_pos small
  intro i mem
  simp at mem
  exact (same i (by simp; omega)).trans (desc.kept i (by simp; omega))

end Block


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
