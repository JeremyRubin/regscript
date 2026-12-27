import SourceRoute

/-! The fixed and loop-relative bank source paths each compute a
  zero-based index measured from the oldest live element. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bankRegs (op : Alu) (w : Registers) :=
  let t := put w 12 (op.plus (w 11) (2^64-64))
  let t := put t 15 (op.mask (w 11) 7)
  let t := put t 11 (op.plus 0 5)
  put t 12 (op.shift (t 12) 3)

def fixedRow (op : Alu) (w : Registers) :=
  let t := put w 11 (op.left (w 12) 3)
  let t := put t 12 (op.left (w 12) 5)
  let t := put t 12 (op.minus (t 12) (t 11))
  put t 12 (op.plus (t 10) (t 12))

def loopRow (op : Alu) (w : Registers) :=
  let t := put w 14 (op.left (w 12) 3)
  let t := put t 12 (op.left (w 12) 5)
  let t := put t 12 (op.minus (t 12) (t 14))
  put t 12 (op.plus (t 11) (t 12))

structure BankCode (code : List Insn) (source : Nat) : Prop where
  mode : ∀ op w, runSegment code op 5 (source+79) w =
    let t := bankRegs op w
    if t 11 < t 15 then .tail (address (source+117)) t else .tail (address (source+84)) t
  count : ∀ op w, runSegment code op 3 (source+84) w =
    .read 8 (op.plus (w 10) 344) fun p =>
    .read 4 (op.plus p 1540) fun n =>
      let t := put (put w 10 p) 11 (op.signed 32 n)
      if t 12 ≥ t 11 then .tail (address (source+158)) t else .tail (address (source+87)) t
  fixed : ∀ op w, runSegment code op 6 (source+87) w =
    let t := fixedRow op w
    .read 4 (op.plus (t 12) 12) fun n =>
      let u := put t 11 (op.signed 32 n)
      if u 15 ≥ u 11 then .tail (address (source+158)) u else .tail (address (source+93)) u
  offset : ∀ op w, runSegment code op 4 (source+93) w =
    let t := put w 15 (op.xor (w 15) (2^64-1))
    .read 8 (op.plus (t 10) 1560) fun lengths =>
    .read 8 (op.plus (t 10) 1584) fun arena =>
      let u := put (put t 14 lengths) 16 arena
      .tail (address (source+97)) (put u 11 (op.plus (u 11) (u 15)))
  active : ∀ op w, runSegment code op 2 (source+117) w =
    .read 1 (op.plus (w 10) 65) fun flag =>
      if flag = 0 then .tail (address (source+158)) (put w 11 flag)
      else .tail (address (source+119)) (put w 11 flag)
  banks : ∀ op w, runSegment code op 3 (source+119) w =
    .read 8 (op.plus (w 10) 344) fun p =>
    .read 4 (op.plus p 1540) fun n =>
      let t := put (put w 11 p) 14 (op.signed 32 n)
      if t 12 ≥ t 14 then .tail (address (source+158)) t else .tail (address (source+122)) t
  loop : ∀ op w, runSegment code op 7 (source+122) w =
    let t := loopRow op w
    .read 4 (op.plus (t 12) 12) fun n =>
    .read 1 (op.plus (t 10) 64) fun ordinal =>
      let u := put (put t 14 (op.signed 32 n)) 10 ordinal
      if u 10 ≥ u 14 then .tail (address (source+158)) u else .tail (address (source+129)) u
  direction : ∀ op w, runSegment code op 2 (source+129) w =
    let t := put w 16 (op.plus 0 6)
    if t 15 = t 16 then .tail (address (source+133)) t else .tail (address (source+131)) t
  reverse : ∀ op w, runSegment code op 2 (source+131) w =
    let t := put w 10 (op.xor (w 10) (2^64-1))
    .tail (address (source+133)) (put t 10 (op.addWord (t 14) (t 10)))
  age : ∀ op w, runSegment code op 1 (source+133) w =
    if w 10 ≥ w 14 then .tail (address (source+158)) w else .tail (address (source+134)) w
  forward : ∀ op w, runSegment code op 4 (source+134) w =
    let t := put w 10 (op.xor (w 10) (2^64-1))
    .read 8 (op.plus (t 11) 1560) fun lengths =>
    .read 8 (op.plus (t 11) 1584) fun arena =>
      let u := put (put t 15 lengths) 11 arena
      .tail (address (source+138)) (put u 14 (op.plus (u 14) (u 10)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
