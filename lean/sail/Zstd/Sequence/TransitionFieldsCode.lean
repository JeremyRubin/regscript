import Link.Image

/-! Both paths enter the transition reader with an aligned word in t1.
The transition fields are LL, ML, OF, unlike the initialization order. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def transitionReuse (op : Alu) (w : Registers) :=
  put (put w 6 (op.left (w 28) (w 6 % 64))) 31 (op.plus (w 1) 0)

def transitionAlign (op : Alu) (w : Registers) :=
  let pad := op.subWord 0 (w 1)
  let t := put (put (put w 31 (op.plus (w 1) 0)) 7 pad) 7 (op.mask pad 7)
  put t 6 (op.left (w 6) (t 7 % 64))

def transitionBases (w : Registers) (ll off ml : Nat) :=
  put (put (put w 15 ll) 14 ml) 12 off

def transitionTake (op : Alu) (w : Registers) :=
  let rest := op.left (w 6) (w 5 % 64)
  let v := put (put (put w 7 (op.right (w 6) 1)) 28 (op.xor (w 5) (2^64-1))) 5 rest
  let v := put (put v 6 (op.xor (w 16) (2^64-1))) 17 (op.xor (w 17) (2^64-1))
  let v := put (put v 7 (op.right (v 7) (v 28 % 64))) 28 (op.right rest 1)
  let v := put (put v 16 (op.left rest (w 16 % 64))) 5 (op.right (v 28) (v 6 % 64))
  let v := put v 16 (op.right (v 16) 1)
  put v 16 (op.right (v 16) (v 17 % 64))

def transitionSave (op : Alu) (w : Registers) :=
  let v := put (put w 15 (op.plus (w 7) (w 15))) 14 (op.plus (w 5) (w 14))
  put (put v 12 (op.plus (w 16) (w 12))) 31 (op.subWord (w 31) (w 11))

structure TransitionFieldsCode (code : List Insn) (start : Nat) : Prop where
  reuse : ∀ op w, runSegment code op 3 (start+1100) w =
    .tail (address (start+1123)) (transitionReuse op w)
  align : ∀ op w, runSegment code op 4 (start+1119) w =
    .tail (address (start+1123)) (transitionAlign op w)
  bases : ∀ op w, runSegment code op 3 (start+1123) w =
    .read 2 (op.plus (w 15) 0) fun ll =>
    .read 2 (op.plus (w 14) 0) fun ml =>
    .read 2 (op.plus (w 12) 0) fun off =>
      .tail (address (start+1126)) (transitionBases w ll off ml)
  take : ∀ op w, runSegment code op 11 (start+1126) w =
    .tail (address (start+1137)) (transitionTake op w)
  save : ∀ op w, runSegment code op 7 (start+1137) w =
    let v := transitionSave op w
    .write 8 (op.plus (w 2) 72) (v 15) <|
    .write 8 (op.plus (w 2) 64) (v 14) <|
    .write 8 (op.plus (w 2) 80) (v 12) <|
      .tail (address (start+1144)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
