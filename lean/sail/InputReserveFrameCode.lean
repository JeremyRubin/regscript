import InputReserveLaunch
import Link.Spills
import VerifierFetch

/-! The block budget and singleton descriptor come from the immediate
  caller. These branches precede the first operand read. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

def savedRegs : List (Nat × Nat) :=
  [(1,152),(8,144),(9,136),(18,128),(19,120),(20,112),(21,104),
   (22,96),(23,88),(24,80),(25,72),(26,64),(27,56)]

def initialized (op : Alu) (w : Registers) :=
  let t := put (put (put w 20 (op.plus 0 0)) 10 (op.plus 0 0)) 21 (op.plus (w 11) 8)
  let t := put (put (put t 11 0x3d1000) 22 (op.plus 0 63)) 23 (op.plus 0 (2^64-1))
  let t := put (put t 24 (op.plus 0 7)) 25 (op.plus 0x3d1000 (2^64-1792))
  put t 26 (op.plus 0x3d1000 (2^64-1791))

structure FrameCode (c : List Insn) : Prop where
  push : ∀ op w, runSegment c op 14 48 w =
    let f := op.plus (w 2) (2^64-160)
    Spill.save op w f (.tail (address (48+14)) (put w 2 f)) savedRegs
  block : ∀ op w, runSegment c op 3 (48+14) w =
    let t := put (put w 9 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 9 = 0 then .tail (address (48+27)) t else .tail (address (48+17)) t
  out : ∀ op w, runSegment c op 2 (48+17) w =
    let t := put w 8 (op.plus (w 13) 0)
    if w 13 = 0 then .tail (address (48+27)) t else .tail (address (48+19)) t
  input : ∀ op w, runSegment c op 2 (48+19) w =
    let t := put w 18 (op.plus (w 12) 0)
    if w 11 ≠ 0 then .tail (address (48+22)) t else .tail (address (48+21)) t
  balance : ∀ op w, runSegment c op 4 (48+22) w =
    .read 4 (op.plus (w 9) 0) fun n =>
    let limit := op.plus 0x3d1000 (2^64-1792)
    let t := put (put (put w 12 (op.signed 32 n)) 10 0x3d1000) 10 limit
    if limit ≥ op.signed 32 n then .tail (address (48+42)) t else .tail (address (48+26)) t
  reject : ∀ op w, runSegment c op 1 (48+26) w =
    .tail (address (48+27)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue c (48+27) 160 savedRegs
  empty : ∀ op w, runSegment c op 1 (48+42) w =
    if w 18 = 0 then .tail (address (48+118)) w else .tail (address (48+43)) w
  init : ∀ op w, runSegment c op 10 (48+43) w =
    .tail (address (48+61)) (initialized op w)
  physical : ∀ op w, runSegment c op 2 (48+61) w =
    .read 8 (op.plus (w 21) (2^64-8)) fun n =>
    let t := put w 19 n
    if w 25 < n then .tail (address (48+26)) t else .tail (address (48+63)) t
  program : ∀ op w, runSegment c op 2 (48+63) w =
    .read 8 (op.plus (w 21) 0) fun p =>
    let t := put w 12 p
    if p = 0 then .tail (address (48+53)) t else .tail (address (48+65)) t
  data : ∀ op w, runSegment c op 3 (48+65) w =
    .read 8 (op.plus (w 12) 0) fun src =>
    let t := put (put w 11 src) 10 (op.plus 0 0)
    if src = 0 then .tail (address (48+27)) t else .tail (address (48+68)) t
  length : ∀ op w, runSegment c op 2 (48+68) w =
    .read 8 (op.plus (w 12) 8) fun len =>
    let t := put w 12 len
    if w 25 < len then .tail (address (48+27)) t else .tail (address (48+70)) t
  expansion : ∀ op w, runSegment c op 2 (48+70) w =
    let cap := op.left (w 19) 4
    let t := put w 13 cap
    if cap < w 12 then .tail (address (48+27)) t else .tail (address (48+72)) t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem frame_code : FrameCode code := by
  constructor <;> intro op w <;> rfl

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
