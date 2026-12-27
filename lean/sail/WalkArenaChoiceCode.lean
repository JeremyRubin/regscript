import WalkArenaRead

/-! A bank table with arrays always calls calloc. Other tables first
  compare the free payload bytes with the entire arena size. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

def reserveRegs (op : Alu) (w : Registers) (resident width : Nat) :=
  let t := put (put w 12 (op.signed 32 resident)) 10 width
  let t := put t 12 (op.plus (t 12) (2^64-15))
  let t := put t 12 (op.left (t 12) 32)
  let t := put t 12 (op.right (t 12) 32)
  put t 12 (op.mul (t 12) width)

def residentRegs (op : Alu) (w : Registers) :=
  let t := put w 9 (op.plus 0 0)
  let t := put t 11 (op.left (w 10) 4)
  let t := put t 11 (op.subWord (t 11) (w 10))
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.right (t 11) 32)
  let t := put t 11 (op.plus (w 19) (t 11))
  let t := put t 10 (op.plus (t 11) 2047)
  put t 22 (op.plus (t 10) 1033)

structure ArenaChoice (code : List Insn) (site : Nat) : Prop where
  zero : ∀ op w, runSegment code op 3 (site+55) w =
    runSegment code op 2 (site+56) (put w 10 (op.plus 0 1))
  calloc : Replay.callTarget code (site+56) = some (address 49157)
  skip : ∀ w, runSegment code rv 1 (site+58) w = .tail (address (site+164)) w
  capacity : ∀ op w, runSegment code op 7 (site+154) w =
    .read 4 (op.plus (w 21) 1025) fun resident =>
    .read 4 (op.plus (w 21) 1029) fun width =>
    let t := reserveRegs op w resident width
    if t 12 ≥ w 11 then .tail (address (site+171)) t else .tail (address (site+161)) t
  fresh : ∀ op w, runSegment code op 3 (site+161) w =
    runSegment code op 2 (site+162) (put w 10 (op.plus (w 11) 0))
  malloc : Replay.callTarget code (site+162) = some (address 49156)
  check : ∀ op w, runSegment code op 3 (site+164) w =
    let t := put (put w 9 (op.plus (w 10) 0)) 22 (op.plus (w 10) 0)
    if w 10 ≠ 0 then .tail (address (site+179)) t else .tail (address (site+167)) t
  error : ∀ op w, runSegment code op 4 (site+167) w =
    let t := put (put w 10 (op.plus 0 0)) 11 (op.plus 0 1)
    .write 4 (op.plus (w 21) 1021) (op.low (t 11)) (.tail (address (site+136)) t)
  resident : ∀ op w, runSegment code op 8 (site+171) w =
    .tail (address (site+179)) (residentRegs op w)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
