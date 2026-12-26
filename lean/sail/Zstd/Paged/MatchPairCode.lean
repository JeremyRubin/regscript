import Link.Image
import RegScript.RV.Transfer

/-! A short non-overlapping fragment uses two endpoint copies.
    Chunks shorter than four bytes already hold n−2 in s9. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

inductive Lane where
  | w32 | w16 | w8 | w4 | w2
deriving DecidableEq

def Lane.width : Lane → Nat
  | .w32 => 32 | .w16 => 16 | .w8 => 8 | .w4 => 4 | .w2 => 2

def Lane.pc : Lane → Nat
  | .w32 => 121 | .w16 => 155 | .w8 => 165 | .w4 => 175 | .w2 => 183

def Lane.after (l : Lane) (op : Alu) (w : Registers) :=
  if l = .w2 then w else put w 25 (op.addWord (w 8) (2^64-l.width))

def Lane.steps (l : Lane) := if l = .w2 then 0 else 2

def Lane.args (l : Lane) (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus 0 l.width)) 22 (op.plus 0 l.width)
  put (put t 10 (op.plus (w 20) 0)) 11 (op.plus (w 21) 0)

def endArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 20) (w 25))) 11 (op.plus (w 21) (w 25))
  put t 12 (op.plus (w 22) 0)

def chooseLane (code : List Insn) (start test yes no width : Nat) :=
  ∀ op w, runSegment code op 2 (start+test) w =
    let t := put w 10 (op.plus 0 width)
    if w 8 < t 10 then .tail (address (start+no)) t else .tail (address (start+yes)) t

structure PairCode (code : List Insn) (start : Nat) : Prop where
  distance : ∀ op w, runSegment code op 1 (start+116) w =
    if w 9 < w 8 then .tail (address (start+129)) w else .tail (address (start+117)) w
  size : ∀ op w, runSegment code op 2 (start+117) w =
    let t := put w 25 (op.addWord (w 8) (2^64-2))
    if w 24 < t 25 then .tail (address (start+129)) t else .tail (address (start+119)) t
  w32 : chooseLane code start 119 121 153 32
  w16 : chooseLane code start 153 155 163 16
  w8 : chooseLane code start 163 165 173 8
  w4 : chooseLane code start 173 175 183 4
  first : ∀ (l : Lane) op w, runSegment code op 4 (start+l.pc) w =
    .tail (address (start+l.pc+4)) (l.args op w)
  firstCall : ∀ l : Lane, Replay.callTarget code (start+l.pc+4) = some (address 49152)
  next : ∀ (l : Lane) op w, runSegment code op l.steps (start+l.pc+6) w =
    .tail (address (start+189)) (l.after op w)
  last : ∀ op w, runSegment code op 3 (start+189) w =
    .tail (address (start+192)) (endArgs op w)
  lastCall : Replay.callTarget code (start+192) = some (address 49152)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
