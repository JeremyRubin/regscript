import ZstdBlockReturn

/-! Compressed Huffman weights pass a local input cursor to read_fse.
    The 64 table rows at +472 end exactly where this cursor starts. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightFseArgs (op : Alu) (t : Registers) :=
  let r := put t 26 (op.plus (t 13) 0)
  let r := put (put r 10 (op.plus (t 2) 728)) 11 (op.plus (t 2) 472)
  put (put (put r 12 (op.plus (t 2) 468)) 13 (op.plus 0 6)) 14 (op.plus 0 12)

structure WeightFseCode (code : List Insn) (start reader : Nat) : Prop where
  args : ∀ op t, runSegment code op 10 (start+86) t =
    (.write 8 (op.plus (t 2) 88) (t 14) <|
    .write 8 (op.plus (t 2) 80) (t 10) <|
    .write 8 (op.plus (t 2) 728) (t 22) <|
    .write 8 (op.plus (t 2) 736) (t 21) <|
    .tail (address (start+96)) (weightFseArgs op t))
  call : Replay.callTarget code (start+96) = some (address reader)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
