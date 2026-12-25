import WalkExecStatus

/-! Code obligations for returning from a deque routine. A shared
  IF or REPEAT frame takes priority until its depth matches the
  depth at the call. Only then does the driver restore the reader. -/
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

def returnIndex (op : Alu) (w : Registers) (depth table : Nat) :=
  let t := put (put w 13 (op.signed 32 depth)) 11 table
  let t := put t 10 (op.addWord (t 10) (2^64-1))
  let t := put t 12 (op.left (t 10) 32)
  let t := put t 14 (op.right (t 12) 28)
  put t 14 (op.plus table (t 14))

def returnSlot (op : Alu) (w : Registers) :=
  let t := put w 12 (op.right (w 12) 32)
  let t := put t 12 (op.left (t 12) 4)
  put t 11 (op.plus (t 11) (t 12))

def returnRegs (op : Alu) (w : Registers) (origin first : Nat) :=
  let t := put (put w 12 origin) 13 first
  put t 12 (op.plus origin first)

structure ReturnCode (code : List Insn) (site : Nat) : Prop where
  range : ∀ op w, runSegment code op 3 (site+217) w =
    .read 8 (op.plus (w 20) 368) fun len =>
    .read 8 (op.plus (w 20) 376) fun pos =>
    let t := put (put w 11 len) 12 pos
    if pos ≠ len then .tail (address (site+207)) t else .tail (address (site+220)) t
  depth : ∀ op w, runSegment code op 8 (site+220) w =
    .read 4 (op.plus (w 20) 820) fun depth =>
    .read 8 (op.plus (w 18) 1856) fun table =>
    let t := returnIndex op w depth table
    .read 1 (op.plus (t 14) 12) fun saved =>
    let u := put t 14 saved
    if u 13 ≠ saved then .tail (address (site+207)) u else .tail (address (site+228)) u
  pop : ∀ op w, runSegment code op 4 (site+228) w =
    (.write 4 (op.plus (w 18) 1848) (op.low (w 10)) <|
    .tail (address (site+232)) (returnSlot op w))
  reader : ∀ op w, runSegment code op 9 (site+232) w =
    .read 8 (op.plus (w 8) 80) fun origin =>
    .read 4 (op.plus (w 11) 0) fun first =>
    let t := returnRegs op w origin first
    .write 8 (op.plus (w 20) 360) (t 12) <|
    .read 4 (op.plus (w 11) 4) fun len =>
    .write 8 (op.plus (w 20) 368) len <|
    .read 4 (op.plus (w 11) 8) fun pos =>
    .write 8 (op.plus (w 20) 376) pos <|
    let u := put (put t 12 len) 12 pos
    if w 10 ≠ 0 then .tail (address (site+242)) u else .tail (address (site+241)) u
  clear : ∀ op w, runSegment code op 1 (site+241) w =
    (.write 4 (op.plus (w 18) 1872) (op.low 0) <|
    .tail (address (site+242)) w)
  batch : ∀ op w, runSegment code op 2 (site+242) w =
    .read 1 (op.plus (w 11) 13) fun flag =>
    let t := put w 10 flag
    if flag = 0 then .tail (address (site+215)) t else .tail (address (site+244)) t

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
