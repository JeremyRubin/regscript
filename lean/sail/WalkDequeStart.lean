import WalkExplicitOutcome

/-! The split stack adjustment, reader initialization and pool clear
  at run_deque_program entry. The incoming length lives in a2. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

def dequeView (caller : Registers) :=
  let bottom := caller 2-22576
  put (put caller 2 bottom) 12 (bottom+10560)

def pushedRegs (op : Alu) (caller : Registers) :=
  put caller 2 (op.plus (caller 2) (2^64-2032))

def poolArgs (op : Alu) (w : Registers) :=
  let t := put (put w 13 20480) 13 (op.plus 20480 64)
  let t := put t 2 (op.minus (w 2) (t 13))
  let t := put (put t 9 (op.plus (w 12) 0)) 8 (op.plus (w 10) 0)
  let t := put (put t 10 (op.plus 0 19)) 10 (op.left (op.plus 0 19) 9)
  let t := put t 20 (op.plus (t 2) (t 10))
  let t := put (put t 10 8192) 10 (op.plus 8192 (2^64-8))
  let t := put t 10 (op.plus (t 2) (t 10))
  let t := put t 12 (op.plus 0 1880)
  let t := put (put t 11 8192) 11 (op.plus 8192 (2^64-8))
  put (put t 18 (op.plus (t 2) (t 11))) 11 (op.plus 0 0)

structure DequeStart (code : List Insn) (site : Nat) : Prop where
  push : ∀ op w, runSegment code op 14 (site-365) w =
    let t := pushedRegs op w
    Spill.save op w (t 2) (.tail (address (site-351)) t) dequeSlots
  setup : ∀ op w, runSegment code op 21 (site-351) w =
    let t := poolArgs op w
    .write 8 (op.plus (t 20) 336) (w 11) <|
    .write 8 (op.plus (t 20) 344) (w 12) <|
    .write 8 (op.plus (t 20) 352) 0 <|
    runSegment code op 2 (site-332) t
  call : Replay.callTarget code (site-332) = some (address 49153)
  link : site-332+2 = site-330
  install : ∀ op w, runSegment code op 1 (site-330) w =
    .write 8 (op.plus (w 8) 352) (w 18) (.tail (address (site-329)) w)

def dequeSaved (v caller : Registers) (m : RAM) :=
  applyStores (Spill.saves caller (v 2+20544) dequeSlots) m

def dequeReader (v caller : Registers) (m : RAM) :=
  let a := dequeSaved v caller m
  let a := storeLE a 8 (v 2+10064) (caller 11)
  let a := storeLE a 8 (v 2+10072) (caller 12)
  storeLE a 8 (v 2+10080) 0

def dequeCleared (v caller : Registers) (m : RAM) :=
  Link.fillBytes (dequeReader v caller m) (poolBase v) 0 1880

def dequeInstalled (v caller : Registers) (m : RAM) :=
  storeLE (dequeCleared v caller m) 8 (v 10+352) (poolBase v)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
