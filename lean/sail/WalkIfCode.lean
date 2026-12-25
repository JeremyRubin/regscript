import WalkCompact
import WalkHelper

/-! The packed IF path reads a selector, two CompactSize fields and
  calls enter_branch. The helper first checks the true arm before it
  creates a stack frame. Scan mode never calls rs_source. -/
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
  let t := put (put w 9 (op.plus (w 11) 0)) 11 (op.plus (w 2) 23)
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
  depth : ∀ op w, runSegment code op 5 (start+228) w =
    .read 4 (op.plus (w 12) 460) fun n =>
    .read 4 (op.plus (w 12) 464) fun j =>
      let t := Conditional.depth op w n j
      if t 14 < t 10 then .tail (address (start+530)) t else .tail (address (start+233)) t
  full : ∀ op w, runSegment code op 2 (start+530) w =
    .tail (address (start+545)) (put w 10 (op.plus 0 0))
  args : ∀ op w, runSegment code op 6 (start+233) w =
    runSegment code op 2 (start+237) (selector op w)
  call : Replay.callTarget code (start+237) = some (address byte)
  test : ∀ w, runSegment code rv 1 (start+239) w =
    if w 10 = 0 then .tail (address (start+545)) w else .tail (address (start+240)) w
  yes : Length code (start+240) compact 24 (start+545)
  no : Length code (start+245) compact 8 (start+545)

def arguments (op : Alu) (w : Registers) (n cond yes no : Nat) :=
  let t := put (put (put (put w 11 (op.plus (w 8) 0)) 10 n) 13 cond) 14 yes
  let t := put (put (put t 12 (op.left n 2)) 10 (op.left n 4)) 15 no
  let t := put t 10 (op.minus (t 10) (t 12))
  let t := put t 10 (op.plus (w 8) (t 10))
  put (put (put t 12 (op.plus (t 10) 24)) 10 (op.plus (w 18) 0)) 16 (op.plus (w 9) 0)

structure Entry (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 14 (start+250) w =
    .read 4 (op.plus (w 8) 460) fun n =>
    .read 1 (op.plus (w 2) 23) fun cond =>
    .read 8 (op.plus (w 2) 24) fun yes =>
    .read 8 (op.plus (w 2) 8) fun no =>
      runSegment code op 2 (start+262) (arguments op w n cond yes no)
  call : Replay.callTarget code (start+262) = some (address (start+583))
  room : address (start+264) < 2^64
  test : ∀ w, runSegment code rv 1 (start+264) w =
    if w 10 = 0 then .tail (address (start+545)) w else .tail (address (start+265)) w
  push : ∀ op w, runSegment code op 5 (start+265) w =
    .read 4 (op.plus (w 8) 460) fun n =>
      let t := put (put w 10 (op.signed 32 n)) 10 (op.plus (op.signed 32 n) 1)
      .write 4 (op.plus (w 8) 460) (op.low (t 10)) <|
        .tail (address (start+545)) (put t 10 (op.plus 0 1))

def layout : Helper :=
  ⟨80, 24, [(1,72), (8,64), (9,56), (18,48), (19,40), (20,32), (21,24)],
    by decide, by decide, by decide, by decide, by decide, by decide⟩

def bounds (op : Alu) (w : Registers) (len pos : Nat) :=
  put (put (put w 17 len) 5 pos) 6 (op.minus len pos)

def splitAt (op : Alu) (w : Registers) :=
  let t := put w 14 (op.plus (w 5) (w 14))
  let t := put t 8 (op.left (t 14) 32)
  let t := put t 8 (op.right (t 8) 32)
  put t 5 (op.minus (w 17) (t 8))

structure Enter (code : List Insn) (start : Nat) : Prop where
  len : ∀ op w, runSegment code op 4 (start+583) w =
    .read 8 (op.plus (w 11) 8) fun len =>
    .read 8 (op.plus (w 11) 16) fun pos =>
      let t := bounds op w len pos
      if t 6 ≥ w 14 then .tail (address (start+589)) t else .tail (address (start+587)) t
  reject : ∀ w, runSegment code rv 2 (start+587) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 0) (runSegment code rv 0)
  push : layout.prologue code (start+589)
  splitAt : ∀ op w, runSegment code op 5 (start+597) w =
    let t := Conditional.splitAt op w
    if t 5 ≥ w 15 then .tail (address (start+604)) t else .tail (address (start+602)) t
  fail : ∀ op w, runSegment code op 2 (start+602) w =
    .tail (address (start+611)) (put w 10 (op.plus 0 0))
  scan : ∀ op w, runSegment code op 2 (start+604) w =
    let t := put w 9 (op.plus (w 14) (w 15))
    if w 16 = 0 then .tail (address (start+620)) t else .tail (address (start+606)) t
  save : ∀ op w, runSegment code op 5 (start+606) w =
    (.write 4 (op.plus (w 12) 0) (op.low (w 17)) <|
    .write 4 (op.plus (w 12) 4) (op.low (w 9)) <|
    .write 4 (op.plus (w 12) 8) (op.low 0) <|
    .write 8 (op.plus (w 11) 8) (w 8) <|
      .tail (address (start+611)) (put w 10 (op.plus 0 1)))
  pop : Link.Epilogue code (start+611) layout.size layout.regs

structure Reader (text : List Nat) (start byte compact : Nat) : Prop where
  prefix_ : Prefix (loadLinked text 0) start byte compact
  entry : Entry (loadLinked text 0) start
  enter : Enter (loadLinked text 0) start
  byte : Link.Leaf text byte rsByteBytes
  compact : Link.Leaf text compact rsCompactBytes
  exit_ : ScanExit text start

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
