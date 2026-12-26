import WalkTake
import VerifierCompact

/-! A CompactSize call from the walker leaves an eight-byte local
  output. Preserve the outer spills and bound the effects even on failure. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len reader next fuel dst : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8}

theorem Frame.compact (frame : Frame domain v pc w a)
    (leaf : Link.Leaf text reader rsCompactBytes)
    (call : Link.AtPC text domain s fuel reader w a)
    (link : w 1 = address next) (rd : w 10 = v 12) (out : w 11 = base v+dst)
    (low : dst+8 ≤ 72) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) :
    let z := Verifier.Compact.after (v 12) (base v+dst) p len bs a
    ∃ t, Preserved w t ∧ Frame domain v pc t z ∧ Outside v z m ∧
      t 10 = (if (VM.readCompact bs).isSome then 1 else 0) ∧
      Link.AtPC text domain s (fuel+80) next t z ∧
      ∀ k rest, VM.readCompact bs = some (k,rest) →
        OperandReader (v 12) p len z rest ∧ readLE z 8 (base v+dst) = k := by
  have := h.top
  have := h.room
  have := h.reader
  have := h.bytes
  have := h.fits 2
  have := frame.sp
  obtain ⟨t, abi, status, back, result⟩ :=
    operand_compact leaf call link rd out h.header h.program input (by omega) (by omega) (by omega)
  refine ⟨t, abi, frame.keep (fun i _ q => abi i q) ?_, ?_, status, back, result⟩
  · exact fun i lo hi => Verifier.Compact.outside i (by omega) (by omega)
  exact fun i stack cursor =>
    (Verifier.Compact.outside i cursor (by omega)).trans (same i stack cursor)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
