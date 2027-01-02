import WalkCompact
import WalkHelper

/-! IF reads the selector and both lengths. The inlined range checks
  precede the continuation stores and the source read. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

def depth (op : Alu) (w : Registers) (n j : Nat) :=
  let t := put (put w 10 (op.signed 32 n)) 11 (op.signed 32 j)
  put (put t 10 (op.subWord (t 10) (t 11))) 11 (op.plus 0 31)

def selector (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 19) 0)) 11 (op.plus (w 2) 55)
  put (put t 9 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def sizeArgs (op : Alu) (w : Registers) (slot : Nat) :=
  put (put w 11 (op.plus (w 2) slot)) 10 (op.plus (w 9) 0)

structure Length (code : List Insn) (offset compact slot fail : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 offset w =
    runSegment code op 2 (offset+2) (sizeArgs op w slot)
  call : Replay.callTarget code (offset+2) = some (address compact)
  test : ∀ w, runSegment code rv 1 (offset+4) w =
    if w 10 = 0 then .tail (address fail) w else .tail (address (offset+5)) w

structure Prefix (code : List Insn) (start byte compact : Nat) : Prop where
  depth : ∀ op w, runSegment code op 5 (start+274) w =
    .read 4 (op.plus (w 12) 460) fun n =>
    .read 4 (op.plus (w 12) 464) fun j =>
      let t := Conditional.depth op w n j
      if t 11 < t 10 then .tail (address (start+65)) t else .tail (address (start+279)) t
  full : ∀ op w, runSegment code op 2 (start+65) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 0))
  args : ∀ op w, runSegment code op 6 (start+279) w =
    runSegment code op 2 (start+283) (selector op w)
  call : Replay.callTarget code (start+283) = some (address byte)
  test : ∀ w, runSegment code rv 1 (start+285) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+286)) w
  yes : Length code (start+286) compact 16 (start+154)
  no : Length code (start+291) compact 8 (start+154)

def bounds (op : Alu) (w : Registers) (len pos yes : Nat) :=
  let t := put (put (put w 10 len) 11 pos) 12 yes
  put t 13 (op.minus len pos)

def splitAt (op : Alu) (w : Registers) (no : Nat) :=
  let t := put (put w 20 no) 11 (op.plus (w 11) (w 12))
  let t := put t 12 (op.left (t 11) 32)
  let t := put t 19 (op.right (t 12) 32)
  put t 12 (op.minus (w 10) (t 19))

def slotRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put w 12 n
  let t := put (put t 13 (op.left n 2)) 12 (op.left n 4)
  let t := put t 12 (op.minus (t 12) (t 13))
  let t := put t 21 (op.plus (w 9) (t 12))
  put t 20 (op.plus (w 11) (w 20))

def pushedRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 10 (op.signed 32 n)) 10 (op.plus (op.signed 32 n) 1)

structure Entry (code : List Insn) (start : Nat) : Prop where
  first : ∀ op w, runSegment code op 5 (start+296) w =
    .read 8 (op.plus (w 9) 8) fun len =>
    .read 8 (op.plus (w 9) 16) fun pos =>
    .read 8 (op.plus (w 2) 16) fun yes =>
      let t := bounds op w len pos yes
      if t 13 < yes then .tail (address (start+65)) t else .tail (address (start+301)) t
  second : ∀ op w, runSegment code op 6 (start+301) w =
    .read 8 (op.plus (w 2) 8) fun no =>
      let t := splitAt op w no
      if t 12 < no then .tail (address (start+65)) t else .tail (address (start+307)) t
  prepare : ∀ op w, runSegment code op 7 (start+307) w =
    .read 4 (op.plus (w 9) 460) fun n =>
      let t := slotRegs op w n
      if w 8 = 0 then .tail (address (start+632)) t else .tail (address (start+314)) t
  save : ∀ op w, runSegment code op 3 (start+314) w =
    (.write 4 (op.plus (w 21) 24) (op.low (w 10)) <|
    .write 4 (op.plus (w 21) 28) (op.low (w 20)) <|
    .write 4 (op.plus (w 21) 32) (op.low 0) <|
      .tail (address (start+317)) w)
  push : ∀ op w, runSegment code op 5 (start+317) w =
    .read 4 (op.plus (w 9) 460) fun n =>
      let t := pushedRegs op w n
      .write 8 (op.plus (w 9) 8) (w 19) <|
      .write 4 (op.plus (w 9) 460) (op.low (t 10)) <|
        .tail (address (start+355)) t
  done : ∀ op w, runSegment code op 2 (start+355) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 1))

structure Reader (text : List Nat) (start byte compact : Nat) : Prop where
  prefix_ : Prefix (loadLinked text 0) start byte compact
  entry : Entry (loadLinked text 0) start
  byte : Link.Leaf text byte rsByteBytes
  compact : Link.Leaf text compact rsCompactBytes
  exit_ : ScanExit text start

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
