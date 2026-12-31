import VerifierControl
import VerifierPooled
import VerifierInvoke
import BatchInvokeFields
import Readers
import Readers.Compact
import Execution.Leaves
import ZstdFseWireReject
import Zstd.Build.DirectModes
import Zstd.Build.DirectSymbol
import Zstd.Build.Observe
import Zstd.Huffman.FseList
import Zstd.Huffman.FseRead
import Zstd.Huffman.WeightBitsStart
import Zstd.Huffman.Weights
import Zstd.Huffman.StreamReturn
import Zstd.Huffman.Sequence
import Zstd.Huffman.SequenceTables
import Zstd.Huffman.QueueRun
import Zstd.Huffman.QueueInline
import Zstd.Huffman.InlinePart
import Zstd.Huffman.Iter
import Zstd.Huffman.Finish
import Zstd.Resident.Guard
import Zstd.Resident.Reject
import Zstd.Paged.Size
import Zstd.Paged.ABI
import Zstd.Paged.HeaderExecute
import Zstd.Huffman.Canonical
import Zstd.Sequence.Command
import Zstd.Sequence.IterStart
import Zstd.Sequence.Iterate
import Zstd.Sequence.IterDistance
import Zstd.Sequence.IterAdvance
import ZstdRawRun
import ZstdRepeatVerdict
import ZstdSequenceDirect
import ZstdTableReuse

/-! Sail checks for the verifier and decoder text. Libc.Fetch checks the
linked memory routines separately. These execution proofs cover the entry
gates, readers, batch dispatcher and all four public Zstd entry points. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem entry_points : rs_verify = address 0 ∧ rs_verify_pooled = address 5 ∧
    z16_size = address ZstdPC.size ∧ z16_decode = address ZstdPC.raw ∧
    z16_decode_p2 = address ZstdPC.paged ∧ z16_plan = address ZstdPC.plan := by decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
