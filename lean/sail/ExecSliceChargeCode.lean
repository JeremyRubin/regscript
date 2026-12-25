import ExecSliceFrame

/-! The width check is an unsigned comparison after subtracting
  one in 32 bits. Indexed slices read the loop flag before the
  ordinal. Invalid slices return before updating either counter. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ChargeCode

def checked (op : Alu) (w : Registers) :=
  put (put w 14 (op.addWord (w 20) (2^64-1))) 15 (op.plus 0 519)

def shifted (op : Alu) (w : Registers) (i : Nat) :=
  let off := op.mul (w 18) i
  put (put (put w 10 i) 10 off) 21 (op.plus off (w 21))

def priced (op : Alu) (w : Registers) (left : Nat) :=
  let width := op.addWord (w 20) 0
  let rounded := op.plus width 7
  let t := put (put w 10 left) 19 width
  put (put t 12 rounded) 12 (op.right rounded 3)

def debited (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 14 (op.signed 32 spent)
  put (put t 10 (op.subWord (w 10) (w 12))) 12 (op.plus (t 14) (w 12))

end ChargeCode

open ChargeCode in
structure ChargeCode (code : List Insn) (slice : Nat) : Prop where
  valid : ∀ op w, runSegment code op 2 (slice+100) w =
    let t := put w 10 (op.plus 0 0)
    if w 14 = 0 then .tail (address (slice+141)) t else .tail (address (slice+102)) t
  width : ∀ op w, runSegment code op 3 (slice+102) w =
    let t := checked op w
    if t 15 < t 14 then .tail (address (slice+141)) t else .tail (address (slice+105)) t
  mode : ∀ op w, runSegment code op 2 (slice+105) w =
    let t := put w 12 (op.mask (w 12) 1)
    if t 12 = 0 then .tail (address (slice+112)) t else .tail (address (slice+107)) t
  active : ∀ op w, runSegment code op 2 (slice+107) w =
    .read 1 (op.plus (w 9) 73) fun flag =>
      let t := put w 10 flag
      if flag = 0 then .tail (address (slice+141)) t else .tail (address (slice+109)) t
  offset : ∀ op w, runSegment code op 3 (slice+109) w =
    .read 1 (op.plus (w 9) 72) fun i => .tail (address (slice+112)) (shifted op w i)
  balance : ∀ op w, runSegment code op 5 (slice+112) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := priced op w left
      if left < t 12 then .tail (address (slice+140)) t else .tail (address (slice+117)) t
  debit : ∀ op w, runSegment code op 5 (slice+117) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
      let t := debited op w spent
      .write 4 (op.plus (w 9) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) <|
        .tail (address (slice+122)) t

open ReleaseSliceFields

structure Positioned (w : Registers) (f : Fields) (pos : Nat) : Prop where
  width : w 20 = f.width
  length : w 18 = f.length
  start : w 21 = pos
  selector : w 11 = f.selector.toNat
  bytes : w 22 = f.bytes.toNat
  program : w 13 = f.program.toNat

structure Charged (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (f : Fields) (pos : Nat) : Prop extends Active domain v w pc m, Positioned w f pos where
  amount : w 19 = f.width

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
