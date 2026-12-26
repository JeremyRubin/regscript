import Link.Image

/-! The inlined reverse reader loads a pointer and the last eight
    bytes before the current end, then packs them before alignment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def wideBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 16 base) 17 (op.plus base (u 17))
  let v := put (put (put (put v 16 a) 5 b) 6 c) 7 d
  put (put (put (put v 28 e) 29 f) 30 g) 17 h

def widePack (op : Alu) (u : Registers) :=
  let b := op.left (u 5) 8
  let c := op.left (u 6) 16
  let d := op.left (u 7) 24
  let e := op.left (u 28) 32
  let f := op.left (u 29) 40
  let g := op.left (u 30) 48
  let h := op.left (u 17) 56
  let v := put (put (put (put u 5 b) 7 d) 6 c) 17 h
  let v := put (put (put v 30 g) 29 f) 28 e
  let ab := op.join b (u 16)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 16 ab) 5 cd) 6 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 16 low) 5 mid) 16 (op.join low mid)
  put v 16 (op.join (op.join low mid) h)

structure WideCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op u, runSegment code op 10 (start+829) u =
    .read 8 (op.plus (u 2) 88) fun base =>
      let stop := op.plus base (u 17)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+839)) (wideBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+839) u =
    .tail (address (start+913)) (widePack op u)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
