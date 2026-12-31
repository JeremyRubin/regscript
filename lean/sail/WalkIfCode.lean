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
  let t := put (put w 18 (op.plus (w 19) 0)) 11 (op.plus (w 2) 39)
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
  depth : ∀ op w, runSegment code op 5 (start+189) w =
    .read 4 (op.plus (w 12) 460) fun n =>
    .read 4 (op.plus (w 12) 464) fun j =>
      let t := Conditional.depth op w n j
      if t 11 < t 10 then .tail (address (start+63)) t else .tail (address (start+194)) t
  full : ∀ op w, runSegment code op 2 (start+63) w =
    .tail (address (start+144)) (put w 10 (op.plus 0 0))
  args : ∀ op w, runSegment code op 6 (start+194) w =
    runSegment code op 2 (start+198) (selector op w)
  call : Replay.callTarget code (start+198) = some (address byte)
  test : ∀ w, runSegment code rv 1 (start+200) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (start+201)) w
  yes : Length code (start+201) compact 24 (start+144)
  no : Length code (start+206) compact 16 (start+144)

def bounds (op : Alu) (w : Registers) (len pos yes : Nat) :=
  let t := put (put (put w 11 len) 13 pos) 14 yes
  put t 12 (op.minus len pos)

def splitAt (op : Alu) (w : Registers) (no : Nat) :=
  let t := put (put w 12 no) 13 (op.plus (w 13) (w 14))
  let t := put t 14 (op.left (t 13) 32)
  let t := put t 19 (op.right (t 14) 32)
  put t 14 (op.minus (w 11) (t 19))

def slotRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 (op.plus (w 9) 0)) 14 n
  let t := put (put t 15 (op.left n 2)) 14 (op.left n 4)
  let t := put t 14 (op.minus (t 14) (t 15))
  let t := put t 14 (op.plus (w 9) (t 14))
  put t 12 (op.plus (w 13) (w 12))

def pushedRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 11 (op.signed 32 n)) 11 (op.plus (op.signed 32 n) 1)

structure Entry (code : List Insn) (start : Nat) : Prop where
  first : ∀ op w, runSegment code op 5 (start+211) w =
    .read 8 (op.plus (w 9) 8) fun len =>
    .read 8 (op.plus (w 9) 16) fun pos =>
    .read 8 (op.plus (w 2) 24) fun yes =>
      let t := bounds op w len pos yes
      if t 12 < yes then .tail (address (start+63)) t else .tail (address (start+216)) t
  second : ∀ op w, runSegment code op 6 (start+216) w =
    .read 8 (op.plus (w 2) 16) fun no =>
      let t := splitAt op w no
      if t 14 < no then .tail (address (start+63)) t else .tail (address (start+222)) t
  prepare : ∀ op w, runSegment code op 8 (start+222) w =
    .read 4 (op.plus (w 9) 460) fun n =>
      let t := slotRegs op w n
      if w 8 = 0 then .tail (address (start+485)) t else .tail (address (start+230)) t
  save : ∀ op w, runSegment code op 3 (start+230) w =
    (.write 4 (op.plus (w 14) 24) (op.low (w 11)) <|
    .write 4 (op.plus (w 14) 28) (op.low (w 12)) <|
    .write 4 (op.plus (w 14) 32) (op.low 0) <|
      .tail (address (start+233)) w)
  push : ∀ op w, runSegment code op 5 (start+233) w =
    .read 4 (op.plus (w 10) 460) fun n =>
      let t := pushedRegs op w n
      .write 8 (op.plus (w 10) 8) (w 19) <|
      .write 4 (op.plus (w 10) 460) (op.low (t 11)) <|
        .tail (address (start+338)) t
  done : ∀ op w, runSegment code op 2 (start+338) w =
    .tail (address (start+144)) (put w 10 (op.plus 0 1))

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
