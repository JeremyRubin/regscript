import ExecHashHeader
import ExecHashIndex

/-! CHAIN reads the four header bytes before resolving the seed or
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
  let t := put (put w 12 (op.plus (w 2) 184)) 13 (op.plus (w 2) 136)
  put (put t 10 (op.plus (w 9) 0)) 11 (op.plus (w 18) 0)

def chainTake (op : Alu) (w : Registers) (packed : Nat) :=
  let t := put (put w 11 packed) 10 (op.plus (w 9) 40)
  let lo := op.mask packed 31
  put (put (put t 11 lo) 11 (op.plus lo 1)) 12 (op.plus (w 2) 48)

def chainDigit (op : Alu) (w : Registers) (digit : Nat) :=
  let index := op.plus digit (2^64-49)
  let t := put (put w 13 digit) 10 index
  put (put t 11 (op.mask index 255)) 10 (op.plus 0 14)

def chainLookup (op : Alu) (w : Registers) (p workspace table b : Nat) :=
  let t := put (put w 12 p) 10 workspace
  let t := put (put t 12 (op.plus p (w 11))) 11 table
  put t 19 b

structure ChainReadCode (code : List Insn) (start byte source take segments : Nat) : Prop where
  firstCheck : ReadCheck code (start+114) (start+338)
  secondCall : BaseOp.ByteCall code (start+115) 80 byte
  secondCheck : ReadCheck code (start+119) (start+338)
  stopCall : BaseOp.ByteCall code (start+120) 120 byte
  stopCheck : ReadCheck code (start+124) (start+338)
  packedCall : BaseOp.ByteCall code (start+125) 104 byte
  packedCheck : ReadCheck code (start+129) (start+338)
  seed : ∀ op w, runSegment code op 3 (start+130) w =
    .read 1 (op.plus (w 2) 88) fun sel =>
      let t := put (put w 11 sel) 10 (op.plus 0 255)
      if sel = t 10 then .tail (address (start+189)) t else .tail (address (start+133)) t
  sourceSetup : ∀ op w, runSegment code op 2 (start+133) w =
    .tail (address (start+135)) (put (put w 12 (op.plus (w 2) 48)) 10 (op.plus (w 9) 0))
  sourceCall : Replay.callTarget code (start+135) = some (address source)
  sourceCheck : ∀ op w, runSegment code op 3 (start+137) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+338)) t else .tail (address (start+140)) t
  length : ∀ op w, runSegment code op 3 (start+140) w =
    .read 8 (op.plus (w 2) 56) fun len =>
      let t := put (put w 11 len) 12 (op.plus 0 32)
      if t 12 ≥ len then .tail (address (start+197)) t else .tail (address (start+143)) t
  wide : ∀ w, runSegment code rv 1 (start+143) w = .tail (address (start+338)) w
  streamSetup : ∀ op w, runSegment code op 5 (start+189) w =
    .read 1 (op.plus (w 2) 104) fun field =>
      .tail (address (start+194)) (chainTake op w field)
  streamCall : Replay.callTarget code (start+194) = some (address take)
  streamCheck : ReadCheck code (start+196) (start+338)
  digit : ∀ op w, runSegment code op 5 (start+197) w =
    .read 1 (op.plus (w 2) 80) fun sel =>
      let t := chainDigit op w sel
      if t 10 < t 11 then .tail (address (start+221)) t else .tail (address (start+202)) t
  loop : ∀ op w, runSegment code op 2 (start+202) w =
    .read 1 (op.plus (w 9) 65) fun flag =>
      let t := put w 10 flag
      if flag = 0 then .tail (address (start+338)) t else .tail (address (start+204)) t
  indexedSetup : ∀ op w, runSegment code op 2 (start+204) w =
    .tail (address (start+206)) (put (put w 12 (op.plus (w 2) 1208)) 10 (op.plus (w 9) 0))
  indexedCall : Replay.callTarget code (start+206) = some (address source)
  indexedCheck : ReadCheck code (start+208) (start+338)
  bound : ∀ op w, runSegment code op 3 (start+209) w =
    .read 1 (op.plus (w 9) 64) fun ordinal =>
    .read 8 (op.plus (w 2) 1216) fun len =>
      let t := put (put w 11 ordinal) 10 len
      if ordinal ≥ len then .tail (address (start+337)) t else .tail (address (start+212)) t
  lookup : ∀ op w, runSegment code op 6 (start+212) w =
    .read 8 (op.plus (w 2) 1208) fun p =>
    .read 8 (op.plus (w 9) 0) fun workspace =>
    .read 8 (op.plus workspace 0) fun table =>
    .read 1 (op.plus (op.plus p (w 11)) 0) fun b =>
      let t := chainLookup op w p workspace table b
      if table = 0 then .tail (address (start+239)) t else .tail (address (start+218)) t
  plainSetup : ∀ op w, runSegment code op 3 (start+221) w =
    let t := put (put w 12 (op.plus (w 2) 1208)) 10 (op.plus (w 9) 0)
    .tail (address (start+224)) (put t 11 (op.plus (w 13) 0))
  plainCall : Replay.callTarget code (start+224) = some (address source)
  plainCheck : ReadCheck code (start+226) (start+338)
  index : IndexCode code (start+227) 1208 (start+337)
  setup : ∀ op w, runSegment code op 4 (start+239) w =
    .tail (address (start+243)) (chainSegmentRegs op w)
  call : Replay.callTarget code (start+243) = some (address segments)

theorem Active.slot (h : Active domain v w pc m) (offset : Nat) (inside : offset < 1224) :
    rv.plus (w 2) offset = base v+offset := by
  rw [h.sp]
  have := h.stack.top
  have := h.stack.fits 2
  exact Nat.mod_eq_of_lt (by omega)

theorem Active.machineAddr (h : Active domain v w pc m) :
    rv.plus (w 9) 0 = v 10 := by
  rw [h.machine]
  exact Nat.mod_eq_of_lt (h.stack.fits 10)

theorem ChainReadCode.callSegments {first : Nat}
    (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (image : Link.Image text) (next : Link.AtPC text domain s fuel (start+239) w m)
    (current : Active domain v w pc m) (word : w 19 = first) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+245) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+184 ∧ u 13 = base v+136 ∧ u 19 = first ∧
      Link.AtPC text domain s n segments u m := by
  have setup := next.then_tail image (by decide) (code.setup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := current.stack.top
  have := current.stack.fits 2
  have ptrAt (i : Nat) (small : i ≤ 184) : rv.plus (w 2) i = base v + i := by
    rw [current.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, put (chainSegmentRegs rv w) 1 (address (start+245)), ?_, rfl, ?_, ?_,
    ptrAt 184 (by decide), ptrAt 136 (by decide), word, call⟩
  · unfold chainSegmentRegs
    iterate 5 refine Active.put ?_ _ _ (by decide)
    exact current
  · exact (congrArg (rv.plus · 0) current.machine).trans (Nat.mod_eq_of_lt (current.stack.fits 10))
  exact (congrArg (rv.plus · 0) current.reader).trans (Nat.mod_eq_of_lt (current.stack.fits 11))

theorem ChainReadCode.enter (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+227) w m) (active : Active domain v w pc m)
    (ptr : readLE m 8 (base v+1208) = p) (size : readLE m 8 (base v+1216) = xs.length)
    (value : SourceOp.Borrow domain m p xs) :
    if xs.length ≤ 8 then
      ∃ n u, Active domain v u pc m ∧ u 1 = address (start+245) ∧ u 10 = v 10 ∧
        u 11 = v 11 ∧ u 12 = base v+184 ∧ u 13 = base v+136 ∧ u 19 = VM.unsigned xs ∧
        Link.AtPC text domain s n segments u m
    else PolicyOp.Answer text domain s v pc m false := by
  have index := code.index.run layout image hit active (by decide) ptr size value
  split <;> rename_i bound
  case isFalse =>
    rw [if_neg bound] at index
    exact index
  rw [if_pos bound] at index
  obtain ⟨_, r, current, word, next⟩ := index
  exact code.callSegments image next current word

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
