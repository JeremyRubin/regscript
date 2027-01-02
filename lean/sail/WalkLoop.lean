import WalkByte
import WalkStack

/-! The REPEAT guard, its two linked byte calls and the span check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def guarded (op : Alu) (w : Registers) (loops : Nat) :=
  put (put w 13 (op.signed 32 loops)) 14 (op.plus 0 3)

def firstArgs (op : Alu) (w : Registers) :=
  let t := put (put w 9 (op.plus (w 11) 0)) 18 (op.plus (w 10) 0)
  let t := put t 11 (op.plus (w 2) 24)
  put (put t 8 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def secondArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)

def lengthTest (op : Alu) (w : Registers) (len pos n : Nat) :=
  let t := put (put w 12 len) 14 pos
  put (put t 11 n) 10 (op.minus len pos)

structure LoopCode (code : List Insn) (start reader : Nat) : Prop where
  guard : ∀ op w, runSegment code op 3 (start+62) w =
    .read 4 (op.plus (w 12) 464) fun loops =>
      let t := guarded op w loops
      if t 14 ≥ t 13 then .tail (address (start+107)) t else .tail (address (start+65)) t
  first : ∀ op w, runSegment code op 7 (start+107) w =
    runSegment code op 2 (start+112) (firstArgs op w)
  callOne : Replay.callTarget code (start+112) = some (address reader)
  testOne : ∀ w, runSegment code rv 1 (start+114) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+115)) w
  second : ∀ op w, runSegment code op 4 (start+115) w =
    runSegment code op 2 (start+117) (secondArgs op w)
  callTwo : Replay.callTarget code (start+117) = some (address reader)
  testTwo : ∀ w, runSegment code rv 1 (start+119) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+120)) w
  size : ∀ op w, runSegment code op 5 (start+120) w =
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    .read 1 (op.plus (w 2) 16) fun n =>
      let t := lengthTest op w len pos n
      if t 10 < n then .tail (address (start+65)) t else .tail (address (start+125)) t
  invalid : ∀ op w, runSegment code op 2 (start+65) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 0))
  outcome : ∀ op w, runSegment code op 2 (start+154) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 = op.plus 0 1 then .tail (address (start+169)) t else .tail (address (start+156)) t
  returnStatus : ∀ w, runSegment code rv 1 (start+156) w =
    .tail (address (start+170)) w

structure LoopEntry (text : List Nat) (start reader : Nat) : Prop where
  leaf : Link.Leaf text reader rsByteBytes
  code : LoopCode (loadLinked text 0) start reader
  pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader fuel loops : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

def Invalid (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) :=
  ∃ cost t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s cost pc t m

theorem LoopEntry.rejectZero (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+154) w m) (frame : Frame domain v pc w m)
    (zero : w 10 = 0) : Invalid text domain s v pc m := by
  have step := loop.code.outcome rv w
  dsimp only at step
  rw [zero, if_neg (by decide)] at step
  have next := hit.then_tail loop.leaf.toImage (by decide) step
  have done := next.then_tail loop.leaf.toImage (by decide) (loop.code.returnStatus _)
  obtain ⟨u, abi, value, back⟩ := (frame.write 11 _ (by decide)).finish loop.pop loop.leaf.toImage
    done (Restores.refl _) (fun _ _ _ => rfl)
  exact ⟨_, u, abi, value.trans zero, back⟩

theorem LoopEntry.reject (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+65) w m) (frame : Frame domain v pc w m) :
    Invalid text domain s v pc m := by
  have end_ := hit.then_tail loop.leaf.toImage (by decide) (loop.code.invalid rv w)
  exact loop.rejectZero end_ (frame.write 10 _ (by decide)) rfl

theorem LoopEntry.guard (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+62) w m)
    (stack : Stack domain v) (rd : w 12 = v 12)
    (count : readLE m 4 (v 12+464) = loops) :
    Link.AtPC text domain s (fuel+3) (if 4 ≤ loops then start+65 else start+107)
      (guarded rv w loops) m := by
  have := stack.room
  apply hit.then_segment loop.leaf.toImage (k := 3) (by decide)
  rw [loop.code.guard, rd, show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) count ?_
  have less : guarded rv w loops 14 < guarded rv w loops 13 ↔ 4 ≤ loops := by
    change 3 < sx 32 loops ↔ 4 ≤ loops
    unfold sx
    split <;> omega
  dsimp only
  by_cases full : 4 ≤ loops
  · rw [if_pos full, if_neg (Nat.not_le_of_gt (less.mpr full))]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg full, if_pos (Nat.le_of_not_lt (mt less.mp full))]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
