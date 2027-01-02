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
  put (put w 14 (op.addWord (w 24) (2^64-1))) 15 (op.plus 0 519)

def tagRegs (op : Alu) (w : Registers) (p a : Nat) :=
  let t := put (put w 10 p) 10 (op.plus p (w 21))
  put (put (put t 10 a) 14 (op.mask a 15)) 15 (op.plus 0 15)

def signRegs (op : Alu) (w : Registers) :=
  let top := op.left (w 10) 56
  put (put (put w 10 top) 10 (srai top 56)) 14 (op.plus 0 64)

def fullRegs (op : Alu) (w : Registers) :=
  let t := put (put w 15 (op.mask (w 10) 240)) 16 (op.plus 0 48)
  put t 14 (op.addWord (w 22) 0)

def shifted (op : Alu) (w : Registers) (i : Nat) :=
  let off := op.mul (w 20) i
  put (put (put w 10 i) 10 off) 22 (op.plus off (w 22))

def priced (op : Alu) (w : Registers) (left : Nat) :=
  let width := op.addWord (w 24) 0
  let rounded := op.plus width 7
  let t := put (put w 10 left) 18 width
  put (put t 12 rounded) 12 (op.right rounded 3)

def debited (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 14 (op.signed 32 spent)
  put (put t 10 (op.subWord (w 10) (w 12))) 12 (op.plus (t 14) (w 12))

end ChargeCode

open ChargeCode in
structure ChargeCode (code : List Insn) (slice : Nat) : Prop where
  valid : ∀ op w, runSegment code op 2 (slice+142) w =
    let t := put w 10 (op.plus 0 0)
    if w 14 = 0 then .tail (address (slice+223)) t else .tail (address (slice+144)) t
  width : ∀ op w, runSegment code op 3 (slice+144) w =
    let t := checked op w
    if t 15 < t 14 then .tail (address (slice+223)) t else .tail (address (slice+147)) t
  form : ∀ op w, runSegment code op 2 (slice+147) w =
    let t := put w 10 (op.plus 0 48)
    if w 19 ≠ op.plus 0 48 then .tail (address (slice+182)) t else .tail (address (slice+149)) t
  tag : ∀ op w, runSegment code op 6 (slice+149) w =
    .read 8 (op.plus (w 18) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 21)) 0) fun a =>
      let t := tagRegs op w p a
      if t 14 ≠ t 15 then .tail (address (slice+163)) t else .tail (address (slice+155)) t
  sign : ∀ op w, runSegment code op 4 (slice+155) w =
    let t := signRegs op w
    if op.signedKey (t 10) < op.signedKey (t 14) then .tail (address (slice+182)) t
    else .tail (address (slice+159)) t
  limit : ∀ op w, runSegment code op 3 (slice+159) w =
    let t := put (put w 10 (op.plus (w 20) (2^64-57))) 14 (op.plus 0 (2^64-55))
    if t 10 < t 14 then .tail (address (slice+222)) t else .tail (address (slice+162)) t
  accepted : ∀ w, runSegment code rv 1 (slice+162) w = .tail (address (slice+182)) w
  full : ∀ op w, runSegment code op 4 (slice+163) w =
    let t := fullRegs op w
    if t 15 ≠ t 16 then .tail (address (slice+175)) t else .tail (address (slice+167)) t
  first : ∀ op w, runSegment code op 2 (slice+167) w =
    let t := put w 15 (op.plus 0 63)
    if t 15 < t 14 then .tail (address (slice+171)) t else .tail (address (slice+169)) t
  bit : ∀ op w, runSegment code op 2 (slice+169) w =
    let t := put w 15 (op.plus 0 1)
    if t 20 = t 15 then .tail (address (slice+222)) t else .tail (address (slice+171)) t
  start : ∀ w, runSegment code rv 1 (slice+171) w =
    if w 14 ≠ 0 then .tail (address (slice+175)) w else .tail (address (slice+172)) w
  length : ∀ op w, runSegment code op 3 (slice+172) w =
    let t := put (put w 15 (op.plus (w 20) (2^64-2))) 16 (op.plus 0 55)
    if t 15 < t 16 then .tail (address (slice+222)) t else .tail (address (slice+175)) t
  indexed : ∀ op w, runSegment code op 3 (slice+175) w =
    let t := put (put w 10 (op.mask (w 10) 112)) 15 (op.plus 0 64)
    if t 10 ≠ t 15 then .tail (address (slice+182)) t else .tail (address (slice+178)) t
  offsetZero : ∀ w, runSegment code rv 1 (slice+178) w =
    if w 14 ≠ 0 then .tail (address (slice+182)) w else .tail (address (slice+179)) w
  short : ∀ op w, runSegment code op 3 (slice+179) w =
    let t := put (put w 10 (op.plus (w 20) (2^64-49))) 14 (op.plus 0 (2^64-49))
    if t 14 < t 10 then .tail (address (slice+222)) t else .tail (address (slice+182)) t
  mode : ∀ op w, runSegment code op 2 (slice+182) w =
    let t := put w 12 (op.mask (w 12) 1)
    if t 12 = 0 then .tail (address (slice+189)) t else .tail (address (slice+184)) t
  active : ∀ op w, runSegment code op 2 (slice+184) w =
    .read 1 (op.plus (w 9) 65) fun flag =>
      let t := put w 10 flag
      if flag = 0 then .tail (address (slice+223)) t else .tail (address (slice+186)) t
  offset : ∀ op w, runSegment code op 3 (slice+186) w =
    .read 1 (op.plus (w 9) 64) fun i => .tail (address (slice+189)) (shifted op w i)
  balance : ∀ op w, runSegment code op 5 (slice+189) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := priced op w left
      if left < t 12 then .tail (address (slice+222)) t else .tail (address (slice+194)) t
  debit : ∀ op w, runSegment code op 5 (slice+194) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
      let t := debited op w spent
      .write 4 (op.plus (w 9) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) <|
        .tail (address (slice+199)) t

open ReleaseSliceFields

structure Positioned (w : Registers) (f : Fields) (pos : Nat) : Prop where
  width : w 24 = f.width
  length : w 20 = f.length
  start : w 22 = pos
  selector : w 11 = f.selector.toNat
  bytes : w 23 = f.bytes.toNat
  program : w 13 = f.program.toNat

structure Charged (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (f : Fields) (pos : Nat) : Prop extends Active domain v w pc m, Positioned w f pos where
  amount : w 18 = f.width

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
