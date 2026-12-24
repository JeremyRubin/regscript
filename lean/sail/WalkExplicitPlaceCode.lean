import WalkExplicitFill

/-! Bank construction after memset, including the conditional array
  flag store and the back edge shared by arrays and empty deques. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

def formatRegs (op : Alu) (w : Registers) (count base : Nat) :=
  let t := put (put w 11 (op.signed 32 count)) 10 (op.signed 32 base)
  let t := put t 19 (op.plus (t 11) (w 19))
  let t := put t 11 (op.ltU (w 25) (t 10))
  let t := put t 11 (op.subWord 0 (t 11))
  let t := put t 12 (op.mask (t 11) (2^64-2048))
  let t := put t 12 (op.addWord (t 10) (t 12))
  put t 13 (op.addWord (t 12) (2^64-1041))

def quotaRegs (op : Alu) (w : Registers) (used : Nat) :=
  let t := put w 16 (op.ltU (w 12) 521)
  let t := put t 15 (op.signed 32 used)
  let t := put t 16 (op.plus (t 16) (2^64-1))
  let t := put t 13 (op.mask (t 16) (2^64-518))
  let t := put t 13 (op.plus (w 12) (t 13))
  let t := put t 14 (op.subWord (w 27) (t 15))
  let t := put t 17 (op.divideWord (t 14) (t 13))
  let t := put (put t 14 16384) 14 (op.plus 16384 2008)
  put t 14 (op.plus (w 2) (t 14))

def placedRegs (op : Alu) (w : Registers) :=
  let t := put w 10 (op.shift (w 10) 11)
  let t := put t 16 (op.mask (w 16) (2^64-520))
  let t := put t 11 (op.mask (w 11) (w 14))
  put t 12 (op.plus (w 12) (t 16))

def nextBankRegs (op : Alu) (w : Registers) (used : Nat) :=
  let t := put w 10 (op.signed 32 used)
  let t := put t 11 (op.mul (w 14) (w 13))
  let t := put t 21 (op.plus (w 21) (2^64-1))
  let t := put t 18 (op.addWord (w 18) 1)
  let t := put t 10 (op.plus (t 10) (t 11))
  put t 23 (op.plus (w 23) 24)

structure BankPlacement (code : List Insn) (site : Nat) : Prop where
  format : ∀ op w, runSegment code op 10 (site-225) w =
    .read 4 (op.plus (w 20) 8) fun count =>
    .read 4 (op.plus (w 20) 832) fun base =>
    let t := formatRegs op w count base
    .write 4 (op.plus (w 20) 8) (op.low (t 19)) <|
    if t 13 < w 26 then .tail (address (site+135)) t else .tail (address (site-215)) t
  quota : ∀ op w, runSegment code op 12 (site-215) w =
    .read 4 (op.plus (w 20) 4) fun used =>
    let t := quotaRegs op w used
    .read 4 (op.plus (t 14) 0) fun cap =>
    let u := put t 14 (op.signed 32 cap)
    if t 17 < u 14 then .tail (address (site+135)) u else .tail (address (site-203)) u
  stores : ∀ op w, runSegment code op 11 (site-203) w =
    let t := placedRegs op w
    .write 4 (op.plus (w 23) (2^64-12)) (op.low (w 15)) <|
    .write 4 (op.plus (w 23) (2^64-8)) (op.low (w 14)) <|
    .write 4 (op.plus (w 23) (2^64-4)) (op.low 0) <|
    .write 4 (op.plus (w 23) 0) (op.low (t 11)) <|
    .write 4 (op.plus (w 23) 4) (op.low (t 12)) <|
    .write 4 (op.plus (w 23) 8) (op.low (w 13)) <|
    if t 10 = 0 then .tail (address (site-269)) t else .tail (address (site-192)) t
  flag : ∀ op w, runSegment code op 3 (site-192) w =
    (.write 1 (op.plus (w 20) (2^64-8)) (op.byte (op.plus 0 1)) <|
    .tail (address (site-269)) (put w 10 (op.plus 0 1)))
  advance : ∀ op w, runSegment code op 8 (site-269) w =
    .read 4 (op.plus (w 20) 4) fun used =>
    let t := nextBankRegs op w used
    .write 4 (op.plus (w 20) 4) (op.low (t 10)) <|
    if t 21 = 0 then .tail (address (site-143)) t else .tail (address (site-261)) t

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
