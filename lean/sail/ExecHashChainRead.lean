import ExecHashHeader
import ExecHashEncoding
import ExecHashIndex

/-! CHAIN reads the header before resolving the seed or
  index. The two index routes meet at the segment reader. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc site start fuel byte source take segments p len : Nat} {xs tail : Bytes}
  {seed digit stop packed : UInt8}

def chainSegmentRegs (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 2) 200)) 13 (op.plus (w 2) 144)
  put (put t 10 (op.plus (w 9) 0)) 11 (op.plus (w 18) 0)

def chainTake (op : Alu) (w : Registers) (packed : Nat) :=
  let t := put (put w 11 packed) 10 (op.plus (w 9) 40)
  let lo := op.mask packed 31
  put (put (put t 11 lo) 11 (op.plus lo 1)) 12 (op.plus (w 2) 56)

def chainDigit (op : Alu) (w : Registers) (digit : Nat) :=
  let index := op.plus digit (2^64-49)
  let t := put (put w 13 digit) 10 index
  put (put t 11 (op.mask index 255)) 10 (op.plus 0 14)

def chainLookup (op : Alu) (w : Registers) (p workspace table b : Nat) :=
  let t := put (put w 12 p) 10 workspace
  let t := put (put t 12 (op.plus p (w 11))) 11 table
  put t 19 b

def chainMask (op : Alu) (value : Nat) :=
  let low := op.mask value 15
  op.plus (op.ltU 0 (op.plus low (2^64-15))) (2^64-1)

def chainShort (op : Alu) (w : Registers) :=
  let bits := op.left (w 10) 57
  let nibble := op.mask (w 10) 15
  let t := put (put (put w 11 bits) 10 nibble) 11 (op.right bits 61)
  let d := op.plus nibble (2^64-15)
  let a := put (put (put t 11 d) 11 (op.ltU 0 d)) 11 (chainMask op (w 10))
  let sel := op.join (a 11) nibble
  put (put (put a 10 sel) 11 (op.mask sel 255)) 12 (op.plus 0 255)

structure ChainTagCode (code : List Insn) (start byte : Nat) : Prop where
  tag : ∀ op w, runSegment code op 3 (start+107) w =
    .read 1 (op.plus (w 2) 96) fun tag =>
      let t := put (put w 10 (op.signed 8 tag)) 11 (op.plus 0 (2^64-17))
      if op.signedKey (t 11) < op.signedKey (t 10) then .tail (address (start+179)) t
      else .tail (address (start+110)) t
  short : ∀ op w, runSegment code op 12 (start+110) w =
    let t := chainShort op w
    .write 1 (op.plus (w 2) 167) (op.byte (op.right (op.left (w 10) 57) 61)) <|
    .write 1 (op.plus (w 2) 96) (op.byte (t 10)) <|
      if t 11 = t 12 then .tail (address (start+245)) t else .tail (address (start+122)) t
  countCall : BaseOp.ByteCall code (start+179) 167 byte
  countCheck : ReadCheck code (start+183) (start+401)
  long : ∀ op w, runSegment code op 4 (start+184) w =
    .read 1 (op.plus (w 2) 167) fun count =>
    .read 1 (op.plus (w 2) 96) fun tag =>
      let t := put (put (put w 11 count) 10 tag) 12 (op.plus 0 6)
      if t 12 < count then .tail (address (start+119)) t else .tail (address (start+188)) t
  wide : ∀ op w, runSegment code op 3 (start+119) w =
    let t := put (put w 11 (op.mask (w 10) 255)) 12 (op.plus 0 255)
    if t 11 = t 12 then .tail (address (start+245)) t else .tail (address (start+122)) t
  rare : ∀ op w, runSegment code op 4 (start+188) w =
    let plus := op.plus (w 10) 1
    let t := put (put (put w 11 plus) 11 (op.mask plus 255)) 12 (op.plus 0 16)
    if t 11 ≥ t 12 then .tail (address (start+122)) t else .tail (address (start+192)) t
  denied : ∀ w, runSegment code rv 1 (start+192) w = .tail (address (start+400)) w

structure ChainReadCode (code : List Insn) (start byte source take segments : Nat) : Prop where
  firstCheck : ReadCheck code (start+91) (start+401)
  secondCall : BaseOp.ByteCall code (start+92) 88 byte
  secondCheck : ReadCheck code (start+96) (start+401)
  stopCall : BaseOp.ByteCall code (start+97) 128 byte
  stopCheck : ReadCheck code (start+101) (start+401)
  packedCall : BaseOp.ByteCall code (start+102) 112 byte
  packedCheck : ReadCheck code (start+106) (start+401)
  tag : ChainTagCode code start byte
  sourceSetup : ∀ op w, runSegment code op 3 (start+122) w =
    let t := put w 11 (op.mask (w 10) 255)
    .tail (address (start+125)) (put (put t 12 (op.plus (w 2) 56)) 10 (op.plus (w 9) 0))
  sourceCall : Replay.callTarget code (start+125) = some (address source)
  sourceCheck : ∀ op w, runSegment code op 3 (start+127) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+401)) t else .tail (address (start+130)) t
  length : ∀ op w, runSegment code op 3 (start+130) w =
    .read 8 (op.plus (w 2) 64) fun len =>
      let t := put (put w 11 len) 12 (op.plus 0 32)
      if t 12 ≥ len then .tail (address (start+253)) t else .tail (address (start+133)) t
  wide : ∀ w, runSegment code rv 1 (start+133) w = .tail (address (start+401)) w
  streamSetup : ∀ op w, runSegment code op 5 (start+245) w =
    .read 1 (op.plus (w 2) 112) fun field =>
      .tail (address (start+250)) (chainTake op w field)
  streamCall : Replay.callTarget code (start+250) = some (address take)
  streamCheck : ReadCheck code (start+252) (start+401)
  digit : ∀ op w, runSegment code op 5 (start+253) w =
    .read 1 (op.plus (w 2) 88) fun sel =>
      let t := chainDigit op w sel
      if t 10 < t 11 then .tail (address (start+277)) t else .tail (address (start+258)) t
  loop : ∀ op w, runSegment code op 2 (start+258) w =
    .read 1 (op.plus (w 9) 65) fun flag =>
      let t := put w 10 flag
      if flag = 0 then .tail (address (start+401)) t else .tail (address (start+260)) t
  indexedSetup : ∀ op w, runSegment code op 2 (start+260) w =
    .tail (address (start+262)) (put (put w 12 (op.plus (w 2) 1224)) 10 (op.plus (w 9) 0))
  indexedCall : Replay.callTarget code (start+262) = some (address source)
  indexedCheck : ReadCheck code (start+264) (start+401)
  bound : ∀ op w, runSegment code op 3 (start+265) w =
    .read 1 (op.plus (w 9) 64) fun ordinal =>
    .read 8 (op.plus (w 2) 1232) fun len =>
      let t := put (put w 11 ordinal) 10 len
      if ordinal ≥ len then .tail (address (start+400)) t else .tail (address (start+268)) t
  lookup : ∀ op w, runSegment code op 6 (start+268) w =
    .read 8 (op.plus (w 2) 1224) fun p =>
    .read 8 (op.plus (w 9) 0) fun workspace =>
    .read 8 (op.plus workspace 0) fun table =>
    .read 1 (op.plus (op.plus p (w 11)) 0) fun b =>
      let t := chainLookup op w p workspace table b
      if table = 0 then .tail (address (start+295)) t else .tail (address (start+274)) t
  plainSetup : ∀ op w, runSegment code op 3 (start+277) w =
    let t := put (put w 12 (op.plus (w 2) 1224)) 10 (op.plus (w 9) 0)
    .tail (address (start+280)) (put t 11 (op.plus (w 13) 0))
  plainCall : Replay.callTarget code (start+280) = some (address source)
  plainCheck : ReadCheck code (start+282) (start+401)
  index : IndexCode code (start+283) 1224 (start+400)
  setup : ∀ op w, runSegment code op 5 (start+295) w =
    .read 1 (op.plus (w 2) 167) fun count =>
      .tail (address (start+300)) (chainSegmentRegs op (put w 14 count))
  call : Replay.callTarget code (start+300) = some (address segments)

theorem Active.slot (h : Active domain v w pc m) (offset : Nat) (inside : offset < 1240) :
    rv.plus (w 2) offset = base v+offset := by
  rw [h.sp]
  have := h.stack.top
  have := h.stack.fits 2
  exact Nat.mod_eq_of_lt (by omega)

theorem Active.machineAddr (h : Active domain v w pc m) :
    rv.plus (w 9) 0 = v 10 := by
  rw [h.machine]
  exact Nat.mod_eq_of_lt (h.stack.fits 10)

theorem ChainReadCode.callSegments {first count : Nat}
    (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (image : Link.Image text) (next : Link.AtPC text domain s fuel (start+295) w m)
    (current : Active domain v w pc m) (word : w 19 = first)
    (number : readLE m 1 (base v+167) = count) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+302) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+200 ∧ u 13 = base v+144 ∧ u 19 = first ∧ u 14 = count ∧
      Link.AtPC text domain s n segments u m := by
  have setup : Link.AtPC text domain s (fuel+5) (start+300)
      (chainSegmentRegs rv (put w 14 count)) m := by
    apply next.then_segment image (by decide)
    rw [code.setup, current.slot 167 (by decide)]
    have := current.stack.top
    exact Link.Reaches.load (fun i lo hi => current.stack.mapped i (by omega) (by omega))
      number (Link.Reaches.tail _ _ _ _)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := current.stack.top
  have := current.stack.fits 2
  have ptrAt (i : Nat) (small : i ≤ 200) : rv.plus (w 2) i = base v + i := by
    rw [current.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, put (chainSegmentRegs rv (put w 14 count)) 1 (address (start+302)), ?_, rfl, ?_, ?_,
    ptrAt 200 (by decide), ptrAt 144 (by decide), word, rfl, call⟩
  · unfold chainSegmentRegs
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact current
  · exact (congrArg (rv.plus · 0) current.machine).trans (Nat.mod_eq_of_lt (current.stack.fits 10))
  exact (congrArg (rv.plus · 0) current.reader).trans (Nat.mod_eq_of_lt (current.stack.fits 11))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
