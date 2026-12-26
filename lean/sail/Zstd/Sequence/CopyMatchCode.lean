import Link.Image
import RegScript.RV.Transfer

/-! An inlined match uses two equal-width copies for lengths 2..64
no greater than the distance. Other matches seed a prefix and grow it
by at most its current size, so every individual memcpy is disjoint. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

noncomputable section

def setup (op : Alu) (w : Registers) (saved : Nat) :=
  let lit := op.right saved 32
  let dist := op.left (w 23) 32
  let dst := op.plus (w 12) lit
  let v := put (put (put (put w 10 saved) 24 lit) 10 dist) 24 dst
  let v := put (put v 10 (op.right dist 32)) 19 (op.addWord (w 21) (2^64-2))
  put v 10 (op.minus dst (v 10))

def testWidth (code : List Insn) (start pc k yes no : Nat) : Prop :=
  ∀ op w, runSegment code op 2 (start+pc) w =
    let t := put w 10 (op.plus 0 k)
    if w 21 < t 10 then .tail (address (start+no)) t else .tail (address (start+yes)) t

structure DispatchCode (code : List Insn) (start : Nat) : Prop where
  entry : ∀ op w, runSegment code op 10 (start+1368) w =
    .read 8 (op.plus (w 2) 32) fun saved =>
      let t := setup op w saved
      let v := put t 10 (op.plus 0 62)
      .write 8 (op.plus (w 2) 32) (t 10) <|
        if v 10 < v 19 then .tail (address (start+1391)) v else .tail (address (start+1378)) v
  overlap : ∀ op w, runSegment code op 1 (start+1378) w =
    if w 23 < w 21 then .tail (address (start+1391)) w else .tail (address (start+1379)) w
  wide : ∀ op w, runSegment code op 2 (start+1379) w =
    let t := put w 10 (op.plus 0 32)
    if w 21 ≥ t 10 then .tail (address (start+937)) t else .tail (address (start+1381)) t
  next16 : testWidth code start 1381 16 1383 1417
  next8 : testWidth code start 1417 8 1419 1427
  next4 : testWidth code start 1427 4 1429 1437

inductive Pair where
  | lane32 | lane16 | lane8 | lane4 | lane2
deriving DecidableEq

def Pair.width : Pair → Nat
  | .lane32 => 32 | .lane16 => 16 | .lane8 => 8 | .lane4 => 4 | .lane2 => 2

def Pair.pc : Pair → Nat
  | .lane32 => 937 | .lane16 => 1383 | .lane8 => 1419 | .lane4 => 1429 | .lane2 => 1437

def Pair.suffix (lane : Pair) (op : Alu) (w : Registers) :=
  if lane = .lane2 then w else put w 19 (op.addWord (w 21) (2^64-lane.width))

def Pair.steps (lane : Pair) := if lane = .lane32 ∨ lane = .lane2 then 1 else 2

def pairArgs (op : Alu) (w : Registers) (width src : Nat) :=
  let v := put (put w 12 (op.plus 0 width)) 23 (op.plus 0 width)
  put (put v 10 (op.plus (w 24) 0)) 11 src

def lastArgs (op : Alu) (w : Registers) (src : Nat) :=
  let v := put (put w 10 (op.plus (w 24) (w 19))) 11 src
  put (put v 11 (op.plus src (w 19))) 12 (op.plus (w 23) 0)

structure PairCode (code : List Insn) (start : Nat) : Prop where
  first : ∀ lane : Pair, ∀ op w, runSegment code op 4 (start+lane.pc) w =
    .read 8 (op.plus (w 2) 32) fun src =>
      .tail (address (start+lane.pc+4)) (pairArgs op w lane.width src)
  firstCall : ∀ lane : Pair, Replay.callTarget code (start+lane.pc+4) = some (address 49152)
  next : ∀ lane : Pair, ∀ op w, runSegment code op lane.steps (start+lane.pc+6) w =
    .tail (address (start+944)) (lane.suffix op w)
  last : ∀ op w, runSegment code op 4 (start+944) w =
    .read 8 (op.plus (w 2) 32) fun src =>
      .tail (address (start+948)) (lastArgs op w src)
  lastCall : Replay.callTarget code (start+948) = some (address 49152)

def seedArgs (op : Alu) (w : Registers) (src : Nat) :=
  let ext := op.left (w 19) 32
  let v := put (put w 12 ext) 12 (op.right ext 32)
  put (put v 10 (op.plus (w 24) 0)) 11 src

def extendArgs (op : Alu) (w : Registers) :=
  let k := op.left (w 19) 32
  let n := op.left (w 23) 32
  let v := put (put (put w 10 k) 12 n) 10 (op.right k 32)
  let v := put (put v 10 (op.plus (w 24) (v 10))) 12 (op.right n 32)
  put v 11 (op.plus (w 24) 0)

structure GrowCode (code : List Insn) (start : Nat) : Prop where
  limit : ∀ op w, runSegment code op 2 (start+1391) w =
    let t := put w 19 (op.plus (w 23) 0)
    if w 23 < w 21 then .tail (address (start+1394)) t else .tail (address (start+1393)) t
  all : ∀ op w, runSegment code op 1 (start+1393) w =
    .tail (address (start+1394)) (put w 19 (op.plus (w 21) 0))
  seed : ∀ op w, runSegment code op 4 (start+1394) w =
    .read 8 (op.plus (w 2) 32) fun src =>
      .tail (address (start+1398)) (seedArgs op w src)
  seedCall : Replay.callTarget code (start+1398) = some (address 49152)
  more : ∀ op w, runSegment code op 1 (start+1400) w =
    if w 23 < w 21 then .tail (address (start+1412)) w else .tail (address (start+1401)) w
  exit : ∀ op w, runSegment code op 1 (start+1401) w = .tail (address (start+950)) w
  choose : ∀ op w, runSegment code op 3 (start+1412) w =
    let t := put (put w 10 (op.subWord (w 21) (w 19))) 23 (op.plus (w 19) 0)
    if w 19 < t 10 then .tail (address (start+1402)) t else .tail (address (start+1415)) t
  rest : ∀ op w, runSegment code op 2 (start+1415) w =
    .tail (address (start+1402)) (put w 23 (op.plus (w 10) 0))
  extend : ∀ op w, runSegment code op 6 (start+1402) w =
    .tail (address (start+1408)) (extendArgs op w)
  extendCall : Replay.callTarget code (start+1408) = some (address 49152)
  update : ∀ op w, runSegment code op 2 (start+1410) w =
    let t := put w 19 (op.addWord (w 23) (w 19))
    if t 19 ≥ w 21 then .tail (address (start+950)) t else .tail (address (start+1412)) t

def FinishCode (code : List Insn) (start : Nat) : Prop :=
  ∀ op w, runSegment code op 2 (start+950) w =
    .tail (address (start+952))
      (put (put w 11 (op.addWord (w 22) (w 21))) 10 (op.plus (w 8) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
