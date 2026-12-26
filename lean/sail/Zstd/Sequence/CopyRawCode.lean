import Link.Image
import RegScript.RV.Transfer

/-! Linked raw literal paths in compressed_block. The inline store
    and memcpy both spill the consumed length, used to advance the
    source pointer before the shared raw and RLE count update. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

structure CopyRawCode (code : List Insn) (start : Nat) : Prop where
  byte : ∀ op w, runSegment code op 6 (start+1238) w =
    .read 1 (op.plus (w 19) 0) fun b =>
    .read 8 (op.plus (w 2) 24) fun dst =>
    .write 1 (op.plus dst 0) (op.byte b) <|
    .write 8 (op.plus (w 2) 8) (op.plus 0 1) <|
      .tail (address (start+1362)) (put (put (put w 11 b) 10 dst) 10 (op.plus 0 1))
  args : ∀ op w, runSegment code op 5 (start+1355) w =
    .read 8 (op.plus (w 2) 32) fun high =>
    .read 8 (op.plus (w 2) 24) fun dst =>
      let len := op.right high 32
      let r := put (put (put (put w 10 high) 12 len) 10 dst) 11 (op.plus (w 19) 0)
      .write 8 (op.plus (w 2) 8) len (.tail (address (start+1360)) r)
  memcpy : Replay.callTarget code (start+1360) = some (address 49152)
  advance : ∀ op w, runSegment code op 3 (start+1362) w =
    .read 8 (op.plus (w 2) 8) fun len =>
      let ptr := op.plus (w 19) len
      .write 8 (op.plus (w 2) 96) ptr <|
        .tail (address (start+1365)) (put (put w 10 len) 10 ptr)
  finish : ∀ op w, runSegment code op 3 (start+1365) w =
    let left := op.subWord (w 24) (w 22)
    .write 4 (op.plus (w 2) 108) (op.low left) <|
    .read 8 (op.plus (w 2) 24) fun dst =>
      .tail (address (start+1368)) (put (put w 10 left) 12 dst)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
