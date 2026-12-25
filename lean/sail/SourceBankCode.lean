import SourceRoute

/-! The fixed and loop-relative bank source paths converge on a
  zero-based index measured from the oldest live element. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bankRegs (op : Alu) (w : Registers) :=
  let t := put w 14 (op.plus (w 11) (2^64-64))
  let t := put t 15 (op.mask (w 11) 7)
  let t := put t 16 (op.plus 0 5)
  put t 11 (op.shift (t 14) 3)

def fixedRow (op : Alu) (w : Registers) :=
  let t := put w 10 (op.left (w 11) 3)
  let t := put t 11 (op.left (w 11) 5)
  let t := put t 11 (op.minus (t 11) (t 10))
  put t 14 (op.plus (t 12) (t 11))

def loopRow (op : Alu) (w : Registers) :=
  let t := put w 14 (op.left (w 11) 3)
  let t := put t 11 (op.left (w 11) 5)
  let t := put t 11 (op.minus (t 11) (t 14))
  put t 14 (op.plus (t 12) (t 11))

structure BankCode (code : List Insn) (source : Nat) : Prop where
  pool : ∀ op w, runSegment code op 2 (source+74) w =
    .read 8 (op.plus (w 10) 352) fun p =>
      if p = 0 then .tail (address (source+141)) (put w 12 p)
      else .tail (address (source+76)) (put w 12 p)
  mode : ∀ op w, runSegment code op 5 (source+76) w =
    let t := bankRegs op w
    if t 16 < t 15 then .tail (address (source+120)) t else .tail (address (source+81)) t
  count : ∀ op w, runSegment code op 2 (source+81) w =
    .read 4 (op.plus (w 12) 1540) fun n =>
      let t := put w 10 (op.signed 32 n)
      if t 11 ≥ t 10 then .tail (address (source+141)) t else .tail (address (source+83)) t
  fixed : ∀ op w, runSegment code op 6 (source+83) w =
    let t := fixedRow op w
    .read 4 (op.plus (t 14) 12) fun n =>
      let u := put t 10 (op.signed 32 n)
      if u 15 ≥ u 10 then .tail (address (source+141)) u else .tail (address (source+89)) u
  offset : ∀ op w, runSegment code op 4 (source+89) w =
    let t := put w 11 (op.xor (w 15) (2^64-1))
    .read 8 (op.plus (t 12) 1560) fun lengths =>
    .read 8 (op.plus (t 12) 1584) fun arena =>
      let u := put (put t 15 lengths) 12 arena
      .tail (address (source+93)) (put u 11 (op.plus (u 10) (u 11)))
  active : ∀ op w, runSegment code op 2 (source+120) w =
    .read 1 (op.plus (w 10) 73) fun flag =>
      if flag = 0 then .tail (address (source+141)) (put w 14 flag)
      else .tail (address (source+122)) (put w 14 flag)
  banks : ∀ op w, runSegment code op 2 (source+122) w =
    .read 4 (op.plus (w 12) 1540) fun n =>
      let t := put w 14 (op.signed 32 n)
      if t 11 ≥ t 14 then .tail (address (source+141)) t else .tail (address (source+124)) t
  loop : ∀ op w, runSegment code op 7 (source+124) w =
    let t := loopRow op w
    .read 4 (op.plus (t 14) 12) fun n =>
    .read 1 (op.plus (t 10) 72) fun ordinal =>
      let u := put (put t 11 (op.signed 32 n)) 10 ordinal
      if u 10 ≥ u 11 then .tail (address (source+141)) u else .tail (address (source+131)) u
  direction : ∀ op w, runSegment code op 2 (source+131) w =
    let t := put w 16 (op.plus 0 6)
    if t 15 = t 16 then .tail (address (source+135)) t else .tail (address (source+133)) t
  reverse : ∀ op w, runSegment code op 2 (source+133) w =
    let t := put w 10 (op.xor (w 10) (2^64-1))
    .tail (address (source+135)) (put t 10 (op.addWord (t 11) (t 10)))
  age : ∀ op w, runSegment code op 1 (source+135) w =
    if w 10 ≥ w 11 then .tail (address (source+141)) w else .tail (address (source+136)) w
  forward : ∀ op w, runSegment code op 5 (source+136) w =
    let t := put w 10 (op.xor (w 10) (2^64-1))
    .read 8 (op.plus (t 12) 1560) fun lengths =>
    .read 8 (op.plus (t 12) 1584) fun arena =>
      let u := put (put t 15 lengths) 12 arena
      .tail (address (source+93)) (put u 11 (op.plus (u 11) (u 10)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
