import Zstd.Huffman.EmitCoded
import Zstd.Huffman.SequenceState
import Zstd.Sequence.Suffix

/-! The terminal request drains every remaining literal. A successful
    decoder return has both an exact size and the expected output bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)
open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


def residentResult (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (expected : Option (Array UInt8)) (s : Cpu) : Prop :=
  match expected with
  | none => DirectFailure domain v pc s
  | some out => ∃ k r z, Preserved v r ∧ r 10 = 1 ∧ out.size = v 14 ∧
      (∀ i, i < out.size → out[i]? = some (z (v 13 + i))) ∧ Link.AtPC text domain s k pc r z

theorem Emit.copyAll (old : ByteArray) (ss : List Segment) :
    copy old (remaining ss) ss = (drain old ss).map fun result => (result,[]) := by
  induction ss generalizing old with
  | nil => rfl
  | cons seg ss ih =>
    rw [copy,drain,remaining_cons,Nat.min_eq_right (by omega)]
    simp only [Nat.lt_irrefl,↓reduceIte,Nat.add_sub_cancel_left,bind]
    cases read seg.source old seg.available with
    | none => rfl
    | some pair =>
      obtain ⟨cursor,out⟩ := pair
      simp only [Option.bind_some,guard]
      split
      · exact ih out
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
