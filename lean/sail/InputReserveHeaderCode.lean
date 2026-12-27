import InputReserveLaunch
import VerifierLeaf

/-! The reservation parser reads the first byte, an optional bounded
  declaration and the optional extended count. Each reader is a call
  to the same linked leaf used by the verifier. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

def destination (op : Alu) (w : Registers) (offset : Nat) :=
  put (put w 10 (op.plus (w 2) 24)) 11 (op.plus (w 2) offset)

def testReader (c : List Insn) (pos : Nat) :=
  ∀ op w, runSegment c op 1 pos w =
    if w 10 = 0 then .tail (address (48+26)) w else .tail (address (pos+1)) w

def readAt (c : List Insn) (pos offset : Nat) :=
  ∀ op w, runSegment c op 2 pos w =
    .tail (address (pos+2)) (destination op w offset)

structure HeaderCode (c : List Insn) : Prop where
  start : ∀ op w, runSegment c op 3 (48+72) w =
    (.write 8 (op.plus (w 2) 24) (w 11) <|
    .write 8 (op.plus (w 2) 32) (w 12) <|
    .write 8 (op.plus (w 2) 40) 0 <|
    .tail (address (48+75)) w)
  tagArgs : readAt c (48+75) 55
  tagCall : Replay.callTarget c (48+77) = some (address 2234)
  tagOK : testReader c (48+79)
  tag : ∀ op w, runSegment c op 5 (48+80) w =
    .read 1 (op.plus (w 2) 55) fun b =>
    let raw := op.plus 0 (2^64-1)
    let x := op.left b 56
    let t := put (put (put w 10 b) 11 raw) 12 x
    .write 4 (op.plus (w 2) 20) (op.low raw) <|
      if op.signedKey x < op.signedKey 0 then .tail (address (48+91)) t
      else .tail (address (48+85)) t
  low : ∀ op w, runSegment c op 2 (48+85) w =
    let h := op.mask (w 10) 127
    let t := put w 27 h
    if h ≥ w 22 then .tail (address (48+101)) t else .tail (address (48+87)) t
  compact : ∀ op w, runSegment c op 1 (48+87) w =
    if w 11 ≠ w 23 then .tail (address (48+89)) w else .tail (address (48+88)) w
  wordArgs : readAt c (48+91) 20
  wordCall : Replay.callTarget c (48+93) = some (address 2246)
  wordOK : testReader c (48+95)
  contribution : ∀ op w, runSegment c op 2 (48+96) w =
    .read 4 (op.plus (w 2) 20) fun v =>
    let t := put w 11 (op.signed 32 v)
    if w 25 < op.signed 32 v then .tail (address (48+26)) t else .tail (address (48+98)) t
  high : ∀ op w, runSegment c op 3 (48+98) w =
    .read 1 (op.plus (w 2) 55) fun b =>
    let h := op.mask b 127
    let t := put (put w 10 b) 27 h
    if h < w 22 then .tail (address (48+87)) t else .tail (address (48+101)) t
  extraArgs : readAt c (48+101) 54
  extraCall : Replay.callTarget c (48+103) = some (address 2234)
  extraOK : testReader c (48+105)
  banks : ∀ op w, runSegment c op 2 (48+106) w =
    let n := op.plus (w 27) (2^64-63)
    let t := put w 10 n
    if w 24 < n then .tail (address (48+115)) t else .tail (address (48+108)) t
  routines : ∀ op w, runSegment c op 3 (48+108) w =
    .read 1 (op.plus (w 2) 54) fun n =>
    let t := put (put w 11 n) 12 (op.plus 0 8)
    if n ≥ op.plus 0 8 then .tail (address (48+115)) t else .tail (address (48+111)) t
  escape : ∀ op w, runSegment c op 4 (48+111) w =
    let x := op.xor (w 10) 7
    let y := op.xor (w 11) 7
    let z := op.join x y
    let t := put (put (put w 10 x) 11 y) 10 z
    if z ≠ 0 then .tail (address (48+26)) t else .tail (address (48+115)) t
  reload : ∀ op w, runSegment c op 2 (48+115) w =
    .read 4 (op.plus (w 2) 20) fun v =>
    let t := put w 11 (op.signed 32 v)
    if op.signed 32 v = w 23 then .tail (address (48+88)) t else .tail (address (48+117)) t
  skip : ∀ op w, runSegment c op 1 (48+117) w = .tail (address (48+89)) w

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
