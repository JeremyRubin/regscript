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
  let t := put (put w 10 (op.signed 32 n)) 14 (op.signed 32 j)
  put (put t 10 (op.subWord (t 10) (t 14))) 14 (op.plus 0 31)

def selector (op : Alu) (w : Registers) :=
  let t := put (put (put w 18 (op.plus (w 11) 0)) 9 (op.plus (w 13) 0)) 11 (op.plus (w 2) 55)
  put (put t 8 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def sizeArgs (op : Alu) (w : Registers) (slot : Nat) :=
  put (put w 11 (op.plus (w 2) slot)) 10 (op.plus (w 8) 0)

structure Length (code : List Insn) (offset compact slot fail : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 offset w =
    runSegment code op 2 (offset+2) (sizeArgs op w slot)
  call : Replay.callTarget code (offset+2) = some (address compact)
  test : ∀ w, runSegment code rv 1 (offset+4) w =
    if w 10 = 0 then .tail (address fail) w else .tail (address (offset+5)) w

structure Prefix (code : List Insn) (start byte compact : Nat) : Prop where
  depth : ∀ op w, runSegment code op 5 (start+167) w =
    .read 4 (op.plus (w 12) 460) fun n =>
    .read 4 (op.plus (w 12) 464) fun j =>
      let t := Conditional.depth op w n j
      if t 14 < t 10 then .tail (address (start+63)) t else .tail (address (start+172)) t
  full : ∀ op w, runSegment code op 2 (start+63) w =
    .tail (address (start+437)) (put w 10 (op.plus 0 0))
  args : ∀ op w, runSegment code op 7 (start+172) w =
    runSegment code op 2 (start+177) (selector op w)
  call : Replay.callTarget code (start+177) = some (address byte)
  test : ∀ w, runSegment code rv 1 (start+179) w =
    if w 10 = 0 then .tail (address (start+437)) w else .tail (address (start+180)) w
  yes : Length code (start+180) compact 40 (start+437)
  no : Length code (start+185) compact 32 (start+437)

def bounds (op : Alu) (w : Registers) (len pos yes : Nat) :=
  let t := put (put (put w 12 len) 14 pos) 11 yes
  put t 13 (op.minus len pos)

def splitAt (op : Alu) (w : Registers) (no : Nat) :=
  let t := put (put w 13 no) 14 (op.plus (w 14) (w 11))
  let t := put t 11 (op.left (t 14) 32)
  let t := put t 11 (op.right (t 11) 32)
  put t 15 (op.minus (w 12) (t 11))

def slotRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 (op.plus (w 8) 0)) 15 n
  let t := put (put t 16 (op.left n 2)) 15 (op.left n 4)
  let t := put t 15 (op.minus (t 15) (t 16))
  let t := put t 15 (op.plus (w 8) (t 15))
  put t 13 (op.plus (w 14) (w 13))

def pushedRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 12 (op.signed 32 n)) 12 (op.plus (op.signed 32 n) 1)

structure Entry (code : List Insn) (start : Nat) : Prop where
  first : ∀ op w, runSegment code op 5 (start+190) w =
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    .read 8 (op.plus (w 2) 40) fun yes =>
      let t := bounds op w len pos yes
      if t 13 < yes then .tail (address (start+63)) t else .tail (address (start+195)) t
  second : ∀ op w, runSegment code op 6 (start+195) w =
    .read 8 (op.plus (w 2) 32) fun no =>
      let t := splitAt op w no
      if t 15 < no then .tail (address (start+63)) t else .tail (address (start+201)) t
  prepare : ∀ op w, runSegment code op 8 (start+201) w =
    .read 4 (op.plus (w 8) 460) fun n =>
      let t := slotRegs op w n
      if w 18 = 0 then .tail (address (start+479)) t else .tail (address (start+209)) t
  save : ∀ op w, runSegment code op 3 (start+209) w =
    (.write 4 (op.plus (w 15) 24) (op.low (w 12)) <|
    .write 4 (op.plus (w 15) 28) (op.low (w 13)) <|
    .write 4 (op.plus (w 15) 32) (op.low 0) <|
      .tail (address (start+212)) w)
  push : ∀ op w, runSegment code op 5 (start+212) w =
    .read 4 (op.plus (w 10) 460) fun n =>
      let t := pushedRegs op w n
      .write 8 (op.plus (w 10) 8) (w 11) <|
      .write 4 (op.plus (w 10) 460) (op.low (t 12)) <|
        .tail (address (start+314)) t
  done : ∀ op w, runSegment code op 2 (start+314) w =
    .tail (address (start+437)) (put w 10 (op.plus 0 1))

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
