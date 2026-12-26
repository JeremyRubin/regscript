import Link.Image

/-! The reverse reader in the sequence loop also reloads the match
    table pointer from sp+48, even when the live prefix is empty. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def refillCount (op : Alu) (u : Registers) :=
  let v := put u 11 (op.addWord (u 31) 7)
  put (put v 13 (op.shift (v 11) 3)) 19 (op.plus 0 63)

def refillBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 11 base) 13 (op.plus base (u 13))
  let v := put (put (put (put v 11 a) 14 b) 15 c) 16 d
  put (put (put (put v 17 e) 5 f) 6 g) 13 h

def refillPack (op : Alu) (u : Registers) :=
  let b := op.left (u 14) 8
  let c := op.left (u 15) 16
  let d := op.left (u 16) 24
  let e := op.left (u 17) 32
  let f := op.left (u 5) 40
  let g := op.left (u 6) 48
  let h := op.left (u 13) 56
  let v := put (put (put (put u 14 b) 16 d) 15 c) 13 h
  let v := put (put (put v 6 g) 5 f) 17 e
  let ab := op.join b (u 11)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 11 ab) 14 cd) 15 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 11 low) 14 mid) 11 (op.join low mid)
  put v 11 (op.join (op.join low mid) h)

def refillSetup (op : Alu) (u : Registers) (base ml : Nat) :=
  let v := put (put u 11 (op.plus 0 0)) 14 base
  put (put v 13 (op.plus base (u 13))) 16 ml

def refillByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 15 x) 11 (op.right (u 11) 8)
  let v := put (put v 15 (op.left x 56)) 14 (op.plus (u 14) 1)
  put v 11 (op.join (v 15) (v 11))

structure RefillCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op u, runSegment code op 4 (start+966) u =
    let v := refillCount op u
    if u 15 ≥ v 11 then .tail (address (start+996)) v else .tail (address (start+970)) v
  load : ∀ op u, runSegment code op 10 (start+970) u =
    .read 8 (op.plus (u 2) 88) fun base =>
      let stop := op.plus base (u 13)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+980)) (refillBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 16 (start+980) u =
    .read 8 (op.plus (u 2) 48) fun ml =>
      .tail (address (start+1011)) (put (refillPack op u) 16 ml)
  short : ∀ op u, runSegment code op 2 (start+996) u =
    let v := put u 14 (op.plus 0 8)
    if u 11 ≥ v 14 then .tail (address (start+1001)) v else .tail (address (start+998)) v
  zero : ∀ op u, runSegment code op 3 (start+998) u =
    .read 8 (op.plus (u 2) 48) fun ml =>
      .tail (address (start+1011)) (put (put u 11 (op.plus 0 0)) 16 ml)
  setup : ∀ op u, runSegment code op 4 (start+1001) u =
    .read 8 (op.plus (u 2) 88) fun base =>
    .read 8 (op.plus (u 2) 48) fun ml =>
      .tail (address (start+1005)) (refillSetup op u base ml)
  next : ∀ op u, runSegment code op 6 (start+1005) u =
    .read 1 (op.plus (u 14) 0) fun x =>
      let v := refillByte op u x
      if v 14 ≠ u 13 then .tail (address (start+1005)) v else .tail (address (start+1011)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
