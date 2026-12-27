import ExecBankFrame

/-! POP and POPFRONT share the physical slot lookup, length reads and
  meter. Only POPFRONT writes the wrapped head before the new count. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

def rowRegs (op : Alu) (w : Registers) :=
  let x := op.left (w 11) 3
  let y := op.left (w 11) 5
  let offset := op.minus y x
  put (put (put (put w 12 x) 11 y) 11 offset) 11 (op.plus (w 8) offset)

def fields (op : Alu) (w : Registers) (lengths arena offset capacity first stride : Nat) :=
  let t := put (put w 17 (op.plus (w 19) (2^64-4))) 12 (op.plus (w 12) (2^64-1))
  let t := put (put (put t 5 lengths) 6 arena) 7 offset
  put (put (put t 15 (op.signed 32 capacity)) 16 (op.signed 32 first)) 14 stride

def forward (op : Alu) (flag count : Nat) :=
  op.mask (op.plus (op.ltU flag 1) (2^64-1)) count

def selected (op : Alu) (w : Registers) :=
  let eq := op.ltU (w 17) 1
  let mask := op.plus eq (2^64-1)
  put (put (put (put w 17 eq) 17 mask) 17 (op.mask mask (w 12))) 7 (op.plus (w 6) (w 7))

def ring (op : Alu) (i capacity : Nat) :=
  op.subWord i (op.mask (op.plus (op.ltU i capacity) (2^64-1)) capacity)

def located (op : Alu) (w : Registers) :=
  let add := op.addWord (w 16) (w 17)
  let lt := op.ltU add (w 15)
  let mask := op.plus lt (2^64-1)
  let diff := op.mask mask (w 15)
  let i := op.subWord add diff
  let prod := op.mul i (w 14)
  let x := op.left prod 32
  let y := op.right x 32
  let t := put (put (put (put (put w 17 add) 6 lt) 6 mask) 6 diff) 6 i
  put (put (put (put t 17 prod) 17 x) 17 y) 17 (op.plus (w 7) y)

def external (op : Alu) (w : Registers) (n : Nat) :=
  let x := op.left (w 6) 32
  let y := op.right x 31
  put (put (put (put w 6 x) 14 y) 14 (op.plus (w 5) y)) 14 n

def prefixed (op : Alu) (w : Registers) (hi lo : Nat) :=
  let x := op.left hi 8
  let t := put (put (put w 14 hi) 5 lo) 14 x
  put (put t 14 (op.join x lo)) 17 (op.plus (w 17) 2)

def advanced (op : Alu) (w : Registers) :=
  let add := op.addWord (w 16) 1
  let lt := op.ltU add (w 15)
  let mask := op.plus lt (2^64-1)
  let diff := op.mask mask (w 15)
  put (put (put (put (put w 16 add) 17 lt) 17 mask) 15 diff) 15 (op.subWord add diff)

def tested (op : Alu) (w : Registers) (left : Nat) :=
  let x := op.plus (w 14) 7
  put (put (put w 12 left) 11 x) 11 (op.right x 3)

def paid (op : Alu) (w : Registers) (spent ptr : Nat) :=
  let t := put (put w 15 (op.signed 32 spent)) 16 (op.subWord (w 12) (w 11))
  let t := put (put t 12 ptr) 11 (op.plus (op.signed 32 spent) (w 11))
  put (put t 11 (op.plus (w 13) 0)) 13 (op.plus (w 14) 0)

structure LookupCode (code : List Insn) (start : Nat) : Prop where
  row : ∀ op w, runSegment code op 4 (start+98) w =
    .tail (address (start+102)) (rowRegs op w)
  test : ∀ op w, runSegment code op 2 (start+102) w =
    .read 4 (op.plus (w 11) 12) fun n =>
      let t := put w 12 (op.signed 32 n)
      if t 12 = 0 then .tail (address (start+71)) t else .tail (address (start+104)) t
  load : ∀ op w, runSegment code op 8 (start+104) w =
    .read 8 (op.plus (w 8) 1560) fun lengths =>
    .read 8 (op.plus (w 8) 1584) fun arena =>
    .read 4 (op.plus (w 11) 0) fun offset =>
    .read 4 (op.plus (w 11) 4) fun capacity =>
    .read 4 (op.plus (w 11) 8) fun first =>
    .read 4 (op.plus (w 11) 20) fun stride =>
      .tail (address (start+112)) (fields op w lengths arena offset capacity first stride)
  select : ∀ op w, runSegment code op 4 (start+112) w =
    .tail (address (start+116)) (selected op w)
  locate : ∀ op w, runSegment code op 10 (start+116) w =
    let t := located op w
    if w 5 = 0 then .tail (address (start+260)) t else .tail (address (start+126)) t

structure SpanCode (code : List Insn) (start : Nat) : Prop where
  side : ∀ op w, runSegment code op 5 (start+126) w =
    .read 2 (op.plus (op.plus (w 5) (op.right (op.left (w 6) 32) 31)) 0) fun size =>
      .tail (address (start+268)) (external op w size)
  width : ∀ op w, runSegment code op 3 (start+260) w =
    .read 4 (op.plus (w 11) 16) fun width =>
      let t := put (put w 5 (op.signed 32 width)) 6 (op.addWord (w 14) 0)
      if t 6 = t 5 then .tail (address (start+268)) t else .tail (address (start+263)) t
  inlineSize : ∀ op w, runSegment code op 5 (start+263) w =
    .read 1 (op.plus (w 17) 1) fun hi =>
    .read 1 (op.plus (w 17) 0) fun lo =>
      .tail (address (start+268)) (prefixed op w hi lo)

structure CommitCode (code : List Insn) (start : Nat) : Prop where
  save : ∀ op w, runSegment code op 3 (start+268) w =
    let t := put w 5 (op.plus 0 4)
    .write 8 (op.plus (w 2) 8) (w 17) <|
      if w 19 ≠ t 5 then .tail (address (start+277)) t else .tail (address (start+271)) t
  front : ∀ op w, runSegment code op 6 (start+271) w =
    let t := advanced op w
    .write 4 (op.plus (w 11) 8) (op.low (t 15)) (.tail (address (start+277)) t)
  count : ∀ op w, runSegment code op 1 (start+277) w =
    .write 4 (op.plus (w 11) 12) (op.low (w 12)) (.tail (address (start+278)) w)
  balance : ∀ op w, runSegment code op 4 (start+278) w =
    .read 4 (op.plus (w 10) 20) fun n =>
      let t := tested op w n
      if t 12 < t 11 then .tail (address (start+71)) t else .tail (address (start+282)) t
  pay : ∀ op w, runSegment code op 8 (start+282) w =
    .read 4 (op.plus (w 10) 16) fun n =>
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .write 4 (op.plus (w 10) 16) (op.low (op.plus (op.signed 32 n) (w 11))) <|
    .write 4 (op.plus (w 10) 20) (op.low (op.subWord (w 12) (w 11))) <|
      .tail (address (start+290)) (paid op w n ptr)


structure Code (code : List Insn) (start : Nat) : Prop
    extends LookupCode code start, SpanCode code start, CommitCode code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
