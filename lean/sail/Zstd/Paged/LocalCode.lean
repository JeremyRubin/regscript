import Zstd.Sequence.AdvanceCode
import Zstd.Paged.AdvanceState

/-! A sequence fitting in the current page uses the out-of-line
    advance helper. It tail-calls the visitor with the caller's link. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


def localArgs (op : Alu) (w : Registers) (page arg : Nat) :=
  let start := op.mask (w 12) (2^64-2048)
  let size := op.subWord (w 11) start
  let t := put (put (put w 13 start) 12 page) 10 arg
  let t := put (put t 14 (op.left start 32)) 13 size
  let t := put t 11 (op.right (op.left start 32) 32)
  put (put t 13 (op.left size 32)) 13 (op.right (op.left size 32) 32)

structure LocalCode (code : List Insn) (pc : Nat) : Prop where
  page : ∀ op w, runSegment code op 2 (pc+5) w =
    let t := put w 13 (op.mask (w 11) 2047)
    if t 13 = 0 then .tail (address (pc+9)) t else .tail (address (pc+7)) t
  full : ∀ op w, runSegment code op 2 (pc+7) w =
    .read 4 (op.plus (w 10) 12) fun size =>
      let t := put w 13 (op.signed 32 size)
      if w 11 ≠ t 13 then .tail (address (pc+18)) t else .tail (address (pc+9)) t
  notify : ∀ op w, runSegment code op 9 (pc+9) w =
    .read 8 (op.plus (w 10) 152) fun page =>
    .read 8 (op.plus (w 10) 168) fun arg =>
      dispatch code.length (jalrTarget (w 6) 0)
        (localArgs op w page arg) (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
