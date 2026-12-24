import WalkByte
import WalkStack

/-! The REPEAT guard, its two linked byte calls and the span check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def guarded (op : Alu) (w : Registers) (loops : Nat) :=
  put (put (put w 9 (op.plus (w 11) 0)) 10 (op.signed 32 loops)) 11 (op.plus 0 3)

def firstArgs (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 18) 0)) 11 (op.plus (w 2) 24)
  put (put t 10 (op.plus (w 12) 0)) 18 (op.plus (w 12) 0)

def secondArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 8)) 10 (op.plus (w 18) 0)

def lengthTest (op : Alu) (w : Registers) (len pos n : Nat) :=
  let t := put (put (put w 11 (op.plus (w 18) 0)) 12 len) 13 pos
  put (put t 10 n) 14 (op.minus len pos)

structure LoopCode (code : List Insn) (start reader : Nat) : Prop where
  guard : ∀ op w, runSegment code op 4 (start+119) w =
    .read 4 (op.plus (w 12) 464) fun loops =>
      let t := guarded op w loops
      if t 11 < t 10 then .tail (address (start+141)) t else .tail (address (start+123)) t
  first : ∀ op w, runSegment code op 6 (start+123) w =
    runSegment code op 2 (start+127) (firstArgs op w)
  callOne : Replay.callTarget code (start+127) = some (address reader)
  testOne : ∀ w, runSegment code rv 1 (start+129) w =
    if w 10 = 0 then .tail (address (start+141)) w else .tail (address (start+130)) w
  second : ∀ op w, runSegment code op 4 (start+130) w =
    runSegment code op 2 (start+132) (secondArgs op w)
  callTwo : Replay.callTarget code (start+132) = some (address reader)
  testTwo : ∀ w, runSegment code rv 1 (start+134) w =
    if w 10 = 0 then .tail (address (start+141)) w else .tail (address (start+135)) w
  size : ∀ op w, runSegment code op 6 (start+135) w =
    .read 8 (op.plus (w 18) 8) fun len =>
    .read 8 (op.plus (w 18) 16) fun pos =>
    .read 1 (op.plus (w 2) 8) fun n =>
      let t := lengthTest op w len pos n
      if t 14 ≥ n then .tail (address (start+368)) t else .tail (address (start+141)) t
  invalid : ∀ op w, runSegment code op 2 (start+141) w =
    .tail (address (start+161)) (put w 10 (op.plus 0 0))

structure LoopEntry (text : List Nat) (start reader : Nat) : Prop where
  leaf : Link.Leaf text reader rsByteBytes
  code : LoopCode (loadLinked text 0) start reader
  pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader fuel loops : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

def Invalid (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) :=
  ∃ cost t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s cost pc t m

theorem LoopEntry.reject (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+141) w m) (frame : Frame domain v pc w m) :
    Invalid text domain s v pc m := by
  have end_ := hit.then_tail loop.leaf.toImage (by decide) (loop.code.invalid rv w)
  obtain ⟨u, abi, value, done⟩ := (frame.write 10 _ (by decide)).finish loop.pop loop.leaf.toImage
    end_ (Restores.refl _) (fun _ _ _ => rfl)
  exact ⟨_, u, abi, value, done⟩

theorem LoopEntry.guard (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+119) w m)
    (stack : Stack domain v) (rd : w 12 = v 12)
    (count : readLE m 4 (v 12+464) = loops) :
    Link.AtPC text domain s (fuel+4) (if 4 ≤ loops then start+141 else start+123)
      (guarded rv w loops) m := by
  have := stack.room
  apply hit.then_segment loop.leaf.toImage (k := 4) (by decide)
  rw [loop.code.guard, rd, show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) count ?_
  have less : guarded rv w loops 11 < guarded rv w loops 10 ↔ 4 ≤ loops := by
    change 3 < sx 32 loops ↔ 4 ≤ loops
    unfold sx
    split <;> omega
  dsimp only
  simp only [less]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
