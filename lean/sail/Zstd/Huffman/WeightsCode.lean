import Link.Image
import Link.Effects

/-! Each weight is emitted before testing the bit budget. If the
    next transition would overrun the stream, the other state emits
    its final symbol and the histogram replaces the FSE table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

def row (op : Alu) (base state : Nat) :=
  op.plus base (op.right (op.left state 32) 30)

def loaded (op : Alu) (u : Registers) (symbol bits base : Nat) :=
  let v := put u 6 (op.left (u 6) 32)
  let v := put (put v 6 (op.right (v 6) 30)) 6 (row op (u 13) (u 6))
  put (put (put v 29 symbol) 7 bits) 6 base

def emitted (op : Alu) (u : Registers) :=
  put u 28 (op.plus (u 14) (u 11))

def terminal (op : Alu) (u : Registers) (symbol : Nat) :=
  let base := op.plus (u 2) 472
  let v := put (put u 16 (op.left (u 16) 32)) 10 base
  let v := put (put v 11 (op.plus (u 11) 2)) 12 (op.right (v 16) 30)
  let v := put (put v 10 (row op base (u 16))) 15 (op.left (v 11) 32)
  put v 10 symbol

def restored (op : Alu) (u : Registers) (frame limit : Nat) :=
  let v := put (put u 15 (op.right (u 15) 32)) 13 (op.plus (u 26) 0)
  put (put v 10 frame) 14 limit

def suffix (op : Alu) (u : Registers) :=
  let pad := op.subWord 0 (u 5)
  let shift := op.xor (u 7) (2^64-1)
  let v := put (put (put u 29 pad) 5 (op.subWord (u 5) (u 7))) 7 shift
  let v := put v 29 (op.mask pad 7)
  let v := put v 28 (op.left (u 28) (v 29 % 64))
  let v := put v 28 (op.right (v 28) 1)
  put v 7 (op.right (v 28) (shift % 64))

def rotate (op : Alu) (u : Registers) :=
  let v := put (put u 7 (op.plus (u 7) (u 6))) 11 (op.plus (u 11) 1)
  put (put v 6 (op.plus (u 16) 0)) 16 (op.plus (v 7) 0)

structure EmitCode (code : List Insn) (start : Nat) : Prop where
  fetch : ∀ op u, runSegment code op 6 (start+704) u =
    let p := row op (u 13) (u 6)
    .read 1 (op.plus p 2) fun symbol =>
    .read 1 (op.plus p 3) fun bits =>
    .read 2 (op.plus p 0) fun base =>
      .tail (address (start+710)) (loaded op u symbol bits base)
  emit : ∀ op u, runSegment code op 3 (start+710) u =
    let v := emitted op u
    .write 1 (op.plus (v 28) 0) (op.byte (u 29)) <|
      if u 5 < u 7 then .tail (address (start+729)) v else .tail (address (start+713)) v

structure FinishCode (code : List Insn) (start : Nat) : Prop where
  other : ∀ op u, runSegment code op 7 (start+729) u =
    .read 1 (op.plus (row op (op.plus (u 2) 472) (u 16)) 2) fun symbol =>
      .tail (address (start+736)) (terminal op u symbol)
  clear : ∀ op u, runSegment code op 6 (start+736) u =
    (.write 8 (op.plus (u 2) 504) 0 <|
    .write 8 (op.plus (u 2) 512) 0 <|
    .write 8 (op.plus (u 2) 472) 0 <|
    .write 8 (op.plus (u 2) 480) 0 <|
    .write 8 (op.plus (u 2) 488) 0 <|
    .write 8 (op.plus (u 2) 496) 0 (.tail (address (start+742)) u))
  finish : ∀ op u, runSegment code op 6 (start+742) u =
    (.write 1 (op.plus (u 28) 1) (op.byte (u 10)) <|
    .read 8 (op.plus (u 2) 80) fun frame =>
    .read 8 (op.plus (u 2) 88) fun limit =>
      .tail (address (start+309)) (restored op u frame limit))

structure TurnCode (code : List Insn) (start : Nat) : Prop where
  bits : ∀ op u, runSegment code op 7 (start+692) u =
    .tail (address (start+699)) (suffix op u)
  turn : ∀ op u, runSegment code op 5 (start+699) u =
    let v := rotate op u
    if v 11 = u 15 then .tail (address (start+502)) v else .tail (address (start+704)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
