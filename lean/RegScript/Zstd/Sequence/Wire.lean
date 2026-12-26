import RegScript.Zstd.Sequence.Resident
import RegScript.ZstdDecode

/-! A resident payload is a single compressed block. Its entire byte
    array is passed to the literal reader. The window limits output
    and does not impose a second limit on that input slice. -/
namespace RegScript.Zstd.Sequence

variable {input lit tail : ByteArray} {tree : Option Huffman} {window : Nat}

private theorem wire_body
    (read : wireReadLiterals bitRead input window none = some (lit,tree,tail)) :
    runBlocks wire none window input {} #[] window 1 = (do
      let (steps,_) ← readSequences bitRead tail lit.size window initialSeq
      let trace : ZstdBounds.Block := ⟨lit.size,steps.length,steps⟩
      let report := ZstdBounds.block window 0 window trace
      guard report.complete
      let made ← render wireCopy none lit.data #[] 0 steps
      guard (report.written = window)
      return ⟨made,[trace]⟩) := by
  have whole : slice input 0 input.size = some input := by
    simp [slice,guard,ByteArray.extract_zero_size]
  simp [runBlocks,wire,readBlock,whole,read,← readSequences_eq,Decoded.trace,Option.bind_assoc]

private theorem wire_output
    (read : wireReadLiterals bitRead input window none = some (lit,tree,tail)) :
    (runBlocks wire none window input {} #[] window 1).map Result.output = (do
      let (steps,_) ← readSequences bitRead tail lit.size window initialSeq
      let report := ZstdBounds.block window 0 window ⟨lit.size,steps.length,steps⟩
      guard report.complete
      let result ← render wireCopy none lit.data #[] 0 steps
      guard (report.written = window)
      return result) := by
  rw [wire_body read]
  simp only [bind,pure,Option.map_bind,Function.comp_def,Option.map_some]

theorem wire_resident {stream : SeqStream}
    (read : wireReadLiterals bitRead input window none = some (lit,tree,tail))
    (ok : seqHeader seqOps bitRead tail lit.size window initialSeq = some (some stream)) :
    (runBlocks wire none window input {} #[] window 1).map Result.output =
      residentLoop window stream.input stream.tables stream.states stream.left lit.data 0 #[]
        (window-lit.size) initialSeq.recent stream.count := by
  obtain ⟨live,few,fit,_⟩ := first_request ok
  obtain ⟨valid,indices⟩ := header_valid initial_valid (by rwa [wordRead_eq])
    (input := tail) (litCount := lit.size) (limit := window) (s := stream)
  rw [wire_output read]
  simp only [readSequences,readSequencesWith,ok,bind,Option.bind_some]
  exact (residentLoop_eq (lit := lit.data) valid indices live few fit).symm

theorem wire_reject
    (read : wireReadLiterals bitRead input window none = some (lit,tree,tail))
    (bad : seqHeader seqOps bitRead tail lit.size window initialSeq = none) :
    runBlocks wire none window input {} #[] window 1 = none := by
  rw [wire_body read]
  simp [readSequences,readSequencesWith,bad]

theorem wire_empty
    (read : wireReadLiterals bitRead input window none = some (lit,tree,tail))
    (ok : seqHeader seqOps bitRead tail lit.size window initialSeq = some none) :
    (runBlocks wire none window input {} #[] window 1).map Result.output =
      if lit.size = window then some lit.data else none := by
  have bounds : 0 < lit.size ∧ lit.size ≤ window := by
    simp [seqHeader,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨fit,_,_,rest⟩ := ok
    split at rest
    · simp [Option.bind_eq_some_iff] at rest
      exact ⟨Nat.pos_of_ne_zero (by simpa using rest.2),fit⟩
    simp [Option.bind_eq_some_iff] at rest
  rw [wire_output read]
  simp only [readSequences,readSequencesWith,ok,bind,pure,Option.bind_some,ZstdBounds.block]
  rw [if_neg (by simp only [List.length_nil]; omega)]
  by_cases full : lit.size = window <;>
    simp [ZstdBounds.sequences,render,guard,full]

end RegScript.Zstd.Sequence
