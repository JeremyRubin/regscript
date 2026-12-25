import ExecPolicyPairFetch
import RegScript.ReleaseWords

/-! The arithmetic operands share a numeric conversion. The first
  saves its result in s4, keeping the reader in s3. The second
  overwrites s3 and leaves s4 intact. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def reg (side : Bool) := if side then 19 else 20
def entry (side : Bool) := if side then 665 else 51
def signed (side : Bool) := if side then 1003 else 634
def done (side : Bool) := if side then 1023 else 654

def tagged (w : Registers) (sel : Nat) := put (put w 11 sel) 10 15
def sized (w : Registers) (len : Nat) := put (put w 11 len) 10 8

def loaded (op : Alu) (w : Registers) (len : Nat) :=
  let hi := op.left (w 11) 56
  let t := put (put w 12 hi) 10 len
  put (put t 12 (srai hi 56)) 13 (op.plus 0 64)

def masked (side : Bool) (w : Registers) :=
  put (put (put w 11 (rv.mask (w 11) 240)) 12 32) (reg side) 0

def start (side : Bool) (op : Alu) (w : Registers) (p : Nat) :=
  put (put (put w (reg side) (op.plus 0 0)) 11 p) 10 (op.plus p (w 10))

def advance (side : Bool) (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w (reg side)) 8
  let t := put (put w 12 b) (reg side) hi
  put (put t 11 (op.plus (w 11) 1)) (reg side) (op.join hi b)

structure Code (code : List Insn) (policy : Nat) (side : Bool) : Prop where
  tag : ∀ w, runSegment code rv 3 (policy+entry side) w =
    .read 1 (rv.plus (w 2) 560) fun sel =>
      let t := tagged w sel
      if sel ≥ 15 then .tail (address (policy+signed side)) t
      else .tail (address (policy+entry side+3)) t
  width : ∀ w, runSegment code rv 3 (policy+entry side+3) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := sized w len
      if len ≠ 8 then .tail (address (policy+987)) t
      else .tail (address (policy+entry side+6)) t
  direct : ∀ w, runSegment code rv 1 (policy+entry side+6) w =
    .tail (address (policy+signed side+12)) w
  bank : ∀ op w, runSegment code op 5 (policy+signed side) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := loaded op w len
      if op.signedKey (t 12) < op.signedKey (t 13) then .tail (address (policy+signed side+7)) t
      else .tail (address (policy+signed side+5)) t
  check : ∀ w, runSegment code rv 2 (policy+signed side+5) w =
    let t := put w 12 8
    if w 10 ≠ 8 then .tail (address (policy+987)) t
    else .tail (address (policy+signed side+7)) t
  zero : ∀ w, runSegment code rv 4 (policy+signed side+7) w =
    let t := masked side w
    if rv.mask (w 11) 240 = 32 then .tail (address (policy+done side)) t
    else .tail (address (policy+signed side+11)) t
  empty : ∀ w, runSegment code rv 1 (policy+signed side+11) w =
    if w 10 = 0 then .tail (address (policy+done side)) w
    else .tail (address (policy+signed side+12)) w
  init : ∀ op w, runSegment code op 3 (policy+signed side+12) w =
    .read 8 (op.plus (w 2) 16) fun p =>
      .tail (address (policy+signed side+15)) (start side op w p)
  byte : ∀ op w, runSegment code op 5 (policy+signed side+15) w =
    .read 1 (op.plus (w 11) 0) fun b =>
      let t := advance side op w b
      if t 11 ≠ w 10 then .tail (address (policy+signed side+15)) t
      else .tail (address (policy+done side)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
