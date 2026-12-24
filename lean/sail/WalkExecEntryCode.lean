import WalkArenaPointers

/-! The inlined run_deque_main reloads the main span and pool,
  installs two stack pointers and starts a fresh execution reader.
  The loop tests call_count before calling walk_step in run mode. -/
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

def execSetup (op : Alu) (w : Registers) (p n pool : Nat) :=
  let t := put (put (put w 10 p) 11 n) 18 pool
  let t := put (put t 12 16384) 12 (op.plus 16384 2008)
  let t := put t 12 (op.plus (w 2) (t 12))
  let t := put (put t 13 12288) 13 (op.plus 12288 (2^64-1728))
  put t 13 (op.plus (w 2) (t 13))

def execRegs (op : Alu) (w : Registers) :=
  put (put w 19 (op.plus 0 3)) 21 (op.plus 0 1)

def execArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 8192) 10 (op.plus 8192 1896)
  let t := put t 12 (op.plus (w 2) (t 10))
  put (put t 10 (op.plus (w 8) 0)) 11 (op.plus 0 0)

structure ExecEntry (code : List Insn) (site start : Nat) : Prop where
  load : ∀ op w, runSegment code op 9 (site+187) w =
    .read 8 (op.plus (w 2) 8) fun p =>
    .read 8 (op.plus (w 2) 16) fun n =>
    .read 8 (op.plus (w 8) 352) fun pool =>
    .tail (address (site+196)) (execSetup op w p n pool)
  init : ∀ op w, runSegment code op 11 (site+196) w =
    (.write 4 (op.plus (w 20) 820) (op.low 0) <|
    .write 4 (op.plus (w 20) 824) (op.low 0) <|
    .write 1 (op.plus (w 20) 828) (op.byte 0) <|
    .write 8 (op.plus (w 18) 1856) (w 12) <|
    .write 8 (op.plus (w 18) 1864) (w 13) <|
    .write 8 (op.plus (w 20) 360) (w 10) <|
    .write 8 (op.plus (w 20) 368) (w 11) <|
    .write 8 (op.plus (w 20) 376) 0 <|
    .tail (address (site+215)) (execRegs op w))
  count : ∀ op w, runSegment code op 2 (site+215) w =
    .read 4 (op.plus (w 18) 1848) fun n =>
    let t := put w 10 (op.signed 32 n)
    if t 10 = 0 then .tail (address (site+207)) t else .tail (address (site+217)) t
  setup : ∀ op w, runSegment code op 7 (site+207) w =
    runSegment code op 2 (site+212) (execArgs op w)
  call : Replay.callTarget code (site+212) = some (address start)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
