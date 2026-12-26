import Link.Image
import Link.Effects

/-! build_fse places positive symbols in modular step order. The inner
    do-while always advances at least once, even after the final byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

def scatterRegs (op : Alu) (w : Registers) :=
  let eighth := op.shift (w 14) 3
  let half := op.shift (w 14) 1
  let sum := op.plus eighth half
  let r := put (put w 16 (op.plus 0 0)) 17 (op.plus 0 0)
  let t := put (put (put r 5 eighth) 6 half) 5 sum
  put (put t 5 (op.plus sum 3)) 6 (op.addWord (w 14) (2^64-1))

structure ScatterCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 8 (start+29) w =
    .tail (address (start+39)) (scatterRegs op w)
  next : ∀ op w, runSegment code op 2 (start+37) w =
    let idx := op.plus (w 16) 1
    let t := put w 16 idx
    if idx = w 13 then .tail (address (start+53)) t else .tail (address (start+39)) t
  read : ∀ op w, runSegment code op 4 (start+39) w =
    let off := op.left (w 16) 1
    let p := op.plus (w 12) off
    .read 2 (op.plus p 0) fun x =>
      let count := op.signed 16 x
      let t := put (put (put w 7 off) 7 p) 7 count
      if op.signedKey 0 ≥ op.signedKey count then .tail (address (start+37)) t
      else .tail (address (start+43)) t
  clear : ∀ op w, runSegment code op 1 (start+43) w =
    .tail (address (start+44)) (put w 28 (op.plus 0 0))
  write : ∀ op w, runSegment code op 3 (start+44) w =
    let off := op.left (w 17) 2
    let p := op.plus (w 10) off
    .write 1 (op.plus p 2) (op.byte (w 16))
      (.tail (address (start+47)) (put (put w 29 off) 29 p))
  move : ∀ op w, runSegment code op 3 (start+47) w =
    let sum := op.addWord (w 5) (w 17)
    let pos := op.mask sum (w 6)
    let t := put (put w 17 sum) 17 pos
    if pos ≥ w 15 then .tail (address (start+47)) t else .tail (address (start+50)) t
  increment : ∀ op w, runSegment code op 2 (start+50) w =
    let n := op.addWord (w 28) 1
    let t := put w 28 n
    if n ≠ w 7 then .tail (address (start+44)) t else .tail (address (start+52)) t
  done : ∀ op w, runSegment code op 1 (start+52) w =
    .tail (address (start+37)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
