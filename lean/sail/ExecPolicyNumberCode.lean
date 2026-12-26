import ExecPolicyPairFetch
import RegScript.ReleaseWords

/-! The arithmetic operands share a numeric conversion. The first
  saves its result in s4, keeping the reader in s3. The second
  uses a0 for the result and leaves s4 intact. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def reg (side : Bool) := if side then 10 else 20
def entry (side : Bool) := if side then 532 else 78
def signed (side : Bool) := if side then 805 else 501
def done (side : Bool) := if side then 825 else 521

def sourceReg (side : Bool) := if side then 10 else 11
def lengthReg (side : Bool) := if side then 11 else 10
def ptrReg (side : Bool) := if side then 12 else 11
def digitReg (side : Bool) := if side then 13 else 12

def tagged (side : Bool) (w : Registers) (sel : Nat) := put (put w (sourceReg side) sel) (lengthReg side) 15
def sized (side : Bool) (w : Registers) (len : Nat) := put (put w (sourceReg side) len) (lengthReg side) 8

def loaded (side : Bool) (op : Alu) (w : Registers) (len : Nat) :=
  let hi := op.left (w (sourceReg side)) 56
  let t := put (put w 12 hi) (lengthReg side) len
  put (put t 12 (srai hi 56)) 13 (op.plus 0 64)

def masked (side : Bool) (w : Registers) :=
  put (put (put w (ptrReg side) (rv.mask (w (sourceReg side)) 240)) (digitReg side) 32) (reg side) 0

def start (side : Bool) (op : Alu) (w : Registers) (p : Nat) :=
  put (put (put w (reg side) (op.plus 0 0)) (ptrReg side) p) (lengthReg side) (op.plus p (w (lengthReg side)))

def advance (side : Bool) (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w (reg side)) 8
  let t := put (put w (digitReg side) b) (reg side) hi
  put (put t (ptrReg side) (op.plus (w (ptrReg side)) 1)) (reg side) (op.join hi b)

structure Code (code : List Insn) (policy : Nat) (side : Bool) : Prop where
  tag : ∀ w, runSegment code rv 3 (policy+entry side) w =
    .read 1 (rv.plus (w 2) 560) fun sel =>
      let t := tagged side w sel
      if sel ≥ 15 then .tail (address (policy+signed side)) t
      else .tail (address (policy+entry side+3)) t
  width : ∀ w, runSegment code rv 3 (policy+entry side+3) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := sized side w len
      if len ≠ 8 then .tail (address (policy+854)) t
      else .tail (address (policy+entry side+6)) t
  direct : ∀ w, runSegment code rv 1 (policy+entry side+6) w =
    .tail (address (policy+signed side+12)) w
  bank : ∀ op w, runSegment code op 5 (policy+signed side) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := loaded side op w len
      if op.signedKey (t 12) < op.signedKey (t 13) then .tail (address (policy+signed side+7)) t
      else .tail (address (policy+signed side+5)) t
  check : ∀ w, runSegment code rv 2 (policy+signed side+5) w =
    let t := put w 12 8
    if w (lengthReg side) ≠ 8 then .tail (address (policy+854)) t
    else .tail (address (policy+signed side+7)) t
  zero : ∀ w, runSegment code rv 4 (policy+signed side+7) w =
    let t := masked side w
    if rv.mask (w (sourceReg side)) 240 = 32 then .tail (address (policy+done side)) t
    else .tail (address (policy+signed side+11)) t
  empty : ∀ w, runSegment code rv 1 (policy+signed side+11) w =
    if w (lengthReg side) = 0 then .tail (address (policy+done side)) w
    else .tail (address (policy+signed side+12)) w
  init : ∀ op w, runSegment code op 3 (policy+signed side+12) w =
    .read 8 (op.plus (w 2) 16) fun p =>
      .tail (address (policy+signed side+15)) (start side op w p)
  byte : ∀ op w, runSegment code op 5 (policy+signed side+15) w =
    .read 1 (op.plus (w (ptrReg side)) 0) fun b =>
      let t := advance side op w b
      if t (ptrReg side) ≠ w (lengthReg side) then .tail (address (policy+signed side+15)) t
      else .tail (address (policy+done side)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
