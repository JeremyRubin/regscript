import Link.Image

/-! Refresh the lookahead window when the transition widths and the
    sequence extra bits together exceed the first window's capacity.
    Both load paths meet at +1119, just before bit alignment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def transitionCount (op : Alu) (u : Registers) :=
  let v := put u 6 (op.addWord (u 1) 7)
  put v 7 (op.shift (v 6) 3)

def transitionBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 6 base) 7 (op.plus base (u 7))
  let v := put (put (put (put v 6 a) 28 b) 29 c) 30 d
  put (put (put (put v 31 e) 19 f) 23 g) 7 h

def transitionPack (op : Alu) (u : Registers) :=
  let b := op.left (u 28) 8
  let c := op.left (u 29) 16
  let d := op.left (u 30) 24
  let e := op.left (u 31) 32
  let f := op.left (u 19) 40
  let g := op.left (u 23) 48
  let h := op.left (u 7) 56
  let v := put (put (put (put u 28 b) 30 d) 29 c) 7 h
  let v := put (put (put v 23 g) 19 f) 31 e
  let ab := op.join b (u 6)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 6 ab) 28 cd) 29 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 6 low) 28 mid) 6 (op.join low mid)
  put v 6 (op.join (op.join low mid) h)

def transitionSetup (op : Alu) (u : Registers) (base : Nat) :=
  let v := put (put (put u 6 (op.plus 0 0)) 28 (op.ltU (u 7) 1)) 29 base
  let v := put v 7 (op.plus base (u 7))
  put (put v 7 (op.plus (v 7) (v 28))) 28 (op.plus base 0)

def transitionByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 29 x) 6 (op.right (u 6) 8)
  let v := put (put v 29 (op.left x 56)) 28 (op.plus (u 28) 1)
  put v 6 (op.join (v 29) (v 6))

structure TransitionLookCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op u, runSegment code op 3 (start+1072) u =
    let v := transitionCount op u
    if u 19 ≥ v 6 then .tail (address (start+1103)) v else .tail (address (start+1075)) v
  load : ∀ op u, runSegment code op 10 (start+1075) u =
    .read 8 (op.plus (u 2) 88) fun base =>
      let stop := op.plus base (u 7)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+1085)) (transitionBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+1085) u =
    .tail (address (start+1119)) (transitionPack op u)
  short : ∀ op u, runSegment code op 2 (start+1103) u =
    let v := put u 28 (op.plus 0 8)
    if u 6 ≥ v 28 then .tail (address (start+1107)) v else .tail (address (start+1105)) v
  zero : ∀ op u, runSegment code op 2 (start+1105) u =
    .tail (address (start+1119)) (put u 6 (op.plus 0 0))
  setup : ∀ op u, runSegment code op 6 (start+1107) u =
    .read 8 (op.plus (u 2) 88) fun base => .tail (address (start+1113)) (transitionSetup op u base)
  next : ∀ op u, runSegment code op 6 (start+1113) u =
    .read 1 (op.plus (u 28) 0) fun x =>
      let v := transitionByte op u x
      if v 28 ≠ u 7 then .tail (address (start+1113)) v else .tail (address (start+1119)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
