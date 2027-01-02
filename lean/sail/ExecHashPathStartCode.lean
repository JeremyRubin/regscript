import ExecHashPathFeeCode

/-! The charged PATH starts with four descriptors. A leaf hashes those
  four as-is. An inner level replaces the fourth and fifth descriptors
  with the children in the order selected by the low index bit. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

def pathStart (op : Alu) (w : Registers) (spent ptr pre node size : Nat) :=
  let old := op.signed 32 spent
  let t := put (put (put w 13 (op.subWord (w 11) (w 12))) 14 old) 15 ptr
  let t := put (put (put t 16 pre) 17 (op.plus (w 2) 96)) 11 (op.plus (w 2) 88)
  put (put (put t 12 (op.plus old (w 12))) 14 node) 5 size

def pathFlags (op : Alu) (w : Registers) :=
  let flag := op.left (w 10) 56
  put (put w 10 flag) 10 (srai flag 56)

structure PathStartCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 9 (start+429) w =
    (.read 4 (op.plus (w 9) 16) fun spent =>
    .read 8 (op.plus (w 2) 1224) fun ptr =>
    .read 8 (op.plus (w 2) 1232) fun pre =>
    .read 8 (op.plus (w 2) 128) fun node =>
    .read 8 (op.plus (w 2) 136) fun size =>
      .tail (address (start+438)) (pathStart op w spent ptr pre node size))
  descriptors : ∀ op w, runSegment code op 8 (start+438) w =
    (.write 8 (op.plus (w 2) 200) (w 15) <|
    .write 8 (op.plus (w 2) 208) (w 16) <|
    .write 8 (op.plus (w 2) 216) (w 17) <|
    .write 8 (op.plus (w 2) 224) (w 22) <|
    .write 8 (op.plus (w 2) 232) (w 11) <|
    .write 8 (op.plus (w 2) 240) (w 22) <|
    .write 8 (op.plus (w 2) 248) (w 14) <|
    .write 8 (op.plus (w 2) 256) (w 5) <|
      .tail (address (start+446)) w)
  debit : ∀ op w, runSegment code op 8 (start+446) w =
    let t := pathFlags op w
    .write 8 (op.plus (w 2) 96) 0 <|
    .write 4 (op.plus (w 9) 16) (op.low (w 12)) <|
    .write 4 (op.plus (w 9) 20) (op.low (w 13)) <|
    .write 8 (op.plus (w 2) 264) 0 <|
    .write 8 (op.plus (w 2) 272) 0 <|
      if op.signedKey (t 10) < op.signedKey 0 then .tail (address (start+535)) t
      else .tail (address (start+454)) t
  depth : ∀ w, runSegment code rv 1 (start+454) w =
    if w 20 = 0 then .tail (address (start+560)) w else .tail (address (start+455)) w

structure PathLive (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size depth : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  len : w 18 = size
  idx : w 19 = index
  levels : w 20 = depth
  high : w 21 = width-1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
