import Link.Image
import RegScript.RV.Transfer

/-! Inline the single-byte path. Longer raw runs and repeated
    fragments call memcpy and memset, respectively. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

structure PlainCode (code : List Insn) (start : Nat) : Prop where
  fill : ∀ op w, runSegment code op 3 (start+80) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      .read 1 (op.plus src 0) fun byte =>
        .tail (address (start+83)) (put (put (put w 11 src) 11 byte) 12 (op.plus (w 20) 0))
  memset : Replay.callTarget code (start+83) = some (address 49153)
  filled : ∀ op w, runSegment code op 1 (start+85) w = .tail (address (start+203)) w
  raw : ∀ op w, runSegment code op 2 (start+86) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      let t := put w 11 src
      if w 20 ≠ w 21 then .tail (address (start+196)) t else .tail (address (start+88)) t
  byte : ∀ op w, runSegment code op 4 (start+88) w =
    .read 1 (op.plus (w 11) 0) fun b =>
      .write 1 (op.plus (w 10) 0) (op.byte b)
        (.tail (address (start+200)) (put (put w 11 b) 10 (op.plus 0 1)))
  copy : ∀ op w, runSegment code op 1 (start+196) w =
    .tail (address (start+197)) (put w 12 (op.plus (w 20) 0))
  memcpy : Replay.callTarget code (start+197) = some (address 49152)
  copied : ∀ op w, runSegment code op 1 (start+199) w =
    .tail (address (start+200)) (put w 10 (op.plus (w 20) 0))
  advance : ∀ op w, runSegment code op 3 (start+200) w =
    .read 8 (op.plus (w 9) 0) fun src =>
      let next := op.plus src (w 10)
      .write 8 (op.plus (w 9) 0) next (.tail (address (start+203)) (put (put w 11 src) 10 next))
  drain : ∀ op w, runSegment code op 3 (start+203) w =
    .read 4 (op.plus (w 9) 12) fun n =>
      let left := op.subWord (op.signed 32 n) (w 20)
      .write 4 (op.plus (w 9) 12) (op.low left)
        (.tail (address (start+206)) (put (put w 10 (op.signed 32 n)) 10 left))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
