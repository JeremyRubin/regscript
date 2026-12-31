import WalkExecEmpty

/-! Return to the loop on WALK_MORE. Only COMPLETE reads the stream
  counters. Both final results transfer the owner to the same free
  import, including a null owner on the resident path. -/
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
variable {p n start owner storage : Nat}

def streamRegs (op : Alu) (w : Registers) (length pos : Nat) :=
  let t := put (put w 10 length) 11 pos
  let t := put t 10 (op.xor pos length)
  put t 8 (op.ltU (t 10) 1)

structure ExecExit (code : List Insn) (site : Nat) : Prop where
  status : ∀ w, runSegment code rv 1 (site+216) w =
    if w 10 ≠ w 21 then .tail (address (site+276)) w else .tail (address (site+217)) w
  complete : ∀ op w, runSegment code op 2 (site+276) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ t 11 then .tail (address (site+283)) t else .tail (address (site+278)) t
  stream : ∀ op w, runSegment code op 5 (site+278) w =
    .read 8 (op.plus (w 8) 48) fun length =>
    .read 8 (op.plus (w 8) 56) fun pos =>
    .tail (address (site+284)) (streamRegs op w length pos)
  failed : ∀ op w, runSegment code op 1 (site+283) w =
    .tail (address (site+284)) (put w 8 (op.plus 0 0))
  owner : ∀ op w, runSegment code op 3 (site+284) w =
    runSegment code op 2 (site+285) (put w 10 (op.plus (w 9) 0))
  free : Replay.callTarget code (site+285) = some (address 49159)
  result : ∀ op w, runSegment code op 2 (site+287) w =
    .tail (address (site+136)) (put w 10 (op.plus (w 8) 0))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
