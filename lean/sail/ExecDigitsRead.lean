import ExecBaseByte
import SourceReturn

/-! Read the low byte and bit offset of packed DIGITS. The high byte
  survives both reads and supplies the source selector after shifting
  away the top bit of the count. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def digitSourceArgs (op : Alu) (w : Registers) :=
  let hi := op.left (w 10) 56
  let t := put (put w 10 hi) 11 (op.right hi 57)
  put (put t 12 (op.plus (w 2) 8)) 10 (op.plus (w 8) 0)

structure DigitsRead (code : List Insn) (start byte source : Nat) : Prop where
  low : ByteCall code (start+202) 1559 byte
  lowCheck : ∀ w, runSegment code rv 1 (start+206) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+207)) w
  format : ∀ op w, runSegment code op 3 (start+207) w =
    .read 1 (op.plus (w 2) 1583) fun hi =>
      let t := put (put w 10 (op.signed 8 hi)) 11 (op.plus 0 98)
      if op.signedKey (op.signed 8 hi) < op.signedKey (op.plus 0 98)
      then .tail (address (start+382)) t else .tail (address (start+210)) t
  short : ∀ op w, runSegment code op 3 (start+210) w =
    let hi := op.plus (w 10) (2^64-98)
    .write 1 (op.plus (w 2) 1583) (op.byte hi) <|
    .write 1 (op.plus (w 2) 1560) (op.byte 0) <|
      .tail (address (start+213)) (put w 10 hi)
  offset : ByteCall code (start+382) 1560 byte
  offsetCheck : ∀ w, runSegment code rv 1 (start+386) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+387)) w
  long : ∀ op w, runSegment code op 3 (start+387) w =
    .read 1 (op.plus (w 2) 1583) fun hi =>
      let t := put (put w 10 hi) 11 (op.plus 0 29)
      if op.plus 0 29 < hi then .tail (address (start+213)) t else .tail (address (start+390)) t
  canonical : ∀ op w, runSegment code op 2 (start+390) w =
    .read 1 (op.plus (w 2) 1560) fun off =>
      let t := put w 11 off
      if off = 0 then .tail (address (start+738)) t else .tail (address (start+392)) t
  jump : ∀ op w, runSegment code op 1 (start+392) w = .tail (address (start+213)) w
  args : ∀ op w, runSegment code op 6 (start+213) w =
    runSegment code op 2 (start+217) (digitSourceArgs op w)
  call : Replay.callTarget code (start+217) = some (address source)
  room : address (start+219) < 2^64
  status : ∀ w, runSegment code rv 1 (start+219) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+220)) w

namespace DigitsRead

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte source p total : Nat} {hi lo off : UInt8} {rest : List UInt8}

theorem invoke (code : DigitsRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+213) w m)
    (active : ByteCaller domain v w pc m)
    (room : v 10+352 ≤ 2^64) (high : w 10 = hi.toNat) :
    ∃ u, ByteCaller domain v u pc m ∧ u 10 = v 10 ∧ u 12 = base v+8 ∧
      SourceOp.Args u (start+219) (hi.toNat/2).toUInt8 ∧
      Link.AtPC text domain s (fuel+6) source u m := by
  let u := put (digitSourceArgs rv w) 1 (address (start+219))
  have held : Frame domain v u pc m := by
    unfold u digitSourceArgs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have := active.stack.top
  have := active.stack.fits 2
  have machine : u 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits _)
  have out : u 12 = base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have sel : u 11 = (hi.toNat/2).toUInt8.toNat := by
    change rv.right (rv.left (w 10) 56) 57 = _
    rw [high]
    exact (show ∀ i : Fin 256, rv.right (rv.left i.val 56) 57 =
      (i.val/2).toUInt8.toNat by decide +kernel) hi.toFin
  refine ⟨u, ⟨held, active.machine, active.dest, active.reader⟩, machine, out,
    ⟨rfl, code.room, sel, by rw [machine]; exact room, by omega⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.args, Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

theorem branch (code : DigitsRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+219) w m) :
    Link.AtPC text domain s (fuel+1) (if w 10 = 0 then start+739 else start+220) w m := by
  have test := code.status w
  split <;> rename_i zero
  · rw [if_pos zero] at test
    exact hit.then_tail image (by decide) test
  rw [if_neg zero] at test
  exact hit.then_tail image (by decide) test

end DigitsRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
