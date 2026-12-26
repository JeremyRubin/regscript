import Zstd.Paged.Visits
import Zstd.Paged.MatchOutput

/-! The page advance at the end of each fragment has been inlined
    twice. The two copies use distinct output and count registers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def countRegs (op : Alu) (w : Registers) (len pos visit : Nat) :=
  let t := put (put w 10 (op.signed 32 pos)) 14 visit
  put t 11 (op.addWord (t 10) (w len))

def pageRegs (op : Alu) (w : Registers) (page arg : Nat) :=
  let start := op.mask (w 10) (2^64-2048)
  let size := op.subWord (w 11) start
  let t := put (put (put w 13 start) 12 page) 10 arg
  let t := put (put t 15 (op.left start 32)) 13 size
  let t := put t 11 (op.right (op.left start 32) 32)
  put (put t 13 (op.left size 32)) 13 (op.right (op.left size 32) 32)

structure AdvanceCode (code : List Insn) (start send out len : Nat) : Prop where
  update : ∀ op w, runSegment code op 5 start w =
    .read 4 (op.plus (w out) 8) fun pos =>
    .read 8 (op.plus (w out) 160) fun visit =>
      let t := countRegs op w len pos visit
      .write 4 (op.plus (w out) 8) (op.low (t 11)) <|
      if visit = 0 then .tail (address (send+9)) t else .tail (address (start+5)) t
  page : ∀ op w, runSegment code op 2 (start+5) w =
    let t := put w 12 (op.mask (w 11) 2047)
    if t 12 = 0 then .tail (address send) t else .tail (address (start+7)) t
  full : ∀ op w, runSegment code op 2 (start+7) w =
    .read 4 (op.plus (w out) 12) fun size =>
      let t := put w 12 (op.signed 32 size)
      if w 11 = t 12 then .tail (address send) t else .tail (address (start+9)) t
  skip : ∀ op w, runSegment code op 1 (start+9) w = .tail (address (send+9)) w
  notify : ∀ op w, runSegment code op 9 send w =
    .read 8 (op.plus (w out) 152) fun page =>
    .read 8 (op.plus (w out) 168) fun arg =>
      dispatch code.length (jalrTarget (w 14) 0)
        (put (pageRegs op w page arg) 1 (address (send+9))) (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
