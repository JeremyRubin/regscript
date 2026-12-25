import ExecHashFrame
import ExecBaseByteCode

/-! Dispatch HASH, PATH and CHAIN to their first reader calls. The
  release HASH handler checks the deque pointer before reading its fields. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc fuel start byte operand site offset : Nat}

/-- The two input spans of CHAIN and PATH use the same calling sequence.
    They differ only in the stack slot and the return address. -/
structure OperandCall (code : List Insn) (site offset operand : Nat) : Prop where
  setup : ∀ op w, runSegment code op 3 site w =
    let t := put (put w 12 (op.plus (w 2) offset)) 10 (op.plus (w 9) 0)
    .tail (address (site+3)) (put t 11 (op.plus (w 18) 0))
  call : Replay.callTarget code (site+3) = some (address operand)

structure SelectCode (code : List Insn) (start byte operand : Nat) : Prop where
  chainTag : ∀ op w, runSegment code op 1 (start+18) w =
    if w 12 = w 11 then .tail (address (start+103)) w else .tail (address (start+19)) w
  pathTag : ∀ op w, runSegment code op 2 (start+19) w =
    let t := put w 10 (op.plus 0 7)
    if w 12 = t 10 then .tail (address (start+45)) t else .tail (address (start+21)) t
  hashTag : ∀ op w, runSegment code op 2 (start+21) w =
    let t := put w 10 (op.plus 0 1)
    if w 12 ≠ t 10 then .tail (address (start+353)) t else .tail (address (start+23)) t
  packed : ∀ op w, runSegment code op 2 (start+23) w =
    .read 8 (op.plus (w 9) 352) fun pool =>
      let t := put w 10 pool
      if pool = 0 then .tail (address (start+193)) t else .tail (address (start+25)) t
  hashByte : BaseOp.ByteCall code (start+25) 168 byte
  pathOperand : OperandCall code (start+45) 1192 operand
  chainOperand : OperandCall code (start+103) 32 operand

theorem OperandCall.enter (code : OperandCall (loadLinked text 0) site offset operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (active : Active domain v w pc m) (inside : offset+16 ≤ 1208) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (site+5) ∧
      u 10 = v 10 ∧ u 11 = v 11 ∧ u 12 = base v+offset ∧
      Link.AtPC text domain s n operand u m := by
  have setup := hit.then_tail image (by decide) (code.setup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := active.stack.top
  have := active.stack.fits 2
  have out : rv.plus (w 2) offset = base v+offset := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have machine : rv.plus (w 9) 0 = v 10 := by
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have rd : rv.plus (w 18) 0 = v 11 := by
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  refine ⟨_, _, ?_, rfl, machine, rd, out, call⟩
  iterate 4 refine Active.put ?_ _ _ (by decide)
  exact active

theorem Active.enterByte (active : Active domain v w pc m)
    (code : BaseOp.ByteCall (loadLinked text 0) site offset byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (inside : offset < 1208) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (site+4) ∧ u 10 = v 11 ∧
      u 11 = base v+offset ∧ Link.AtPC text domain s n byte u m := by
  have setup := hit.then_tail image (by decide) (code.setup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := active.stack.top
  have := active.stack.fits 2
  have out : rv.plus (w 2) offset = base v+offset := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have rd : rv.plus (w 18) 0 = v 11 := by
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  refine ⟨_, _, ?_, rfl, rd, out, call⟩
  iterate 3 refine Active.put ?_ _ _ (by decide)
  exact active

def selectOffset (op : Nat) :=
  if op = 14 then 103 else if op = 7 then 45 else if op ≠ 1 then 353 else 23

theorem SelectCode.route (code : SelectCode (loadLinked text 0) start byte operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12) :
    ∃ n u, Active domain v u pc m ∧
      Link.AtPC text domain s n (start+selectOffset (v 12)) u m := by
  unfold selectOffset
  have test := code.chainTag rv w
  rw [cmp, op] at test
  by_cases chain : v 12 = 14
  · rw [if_pos chain] at test ⊢
    exact ⟨_, _, active, hit.then_tail image (by decide) test⟩
  rw [if_neg chain] at test ⊢
  have next := hit.then_tail image (by decide) test
  let t := put w 10 7
  have pathTest : runSegment (loadLinked text 0) rv 2 (start+19) w =
      if w 12 = 7 then .tail (address (start+45)) t else .tail (address (start+21)) t :=
    code.pathTag rv w
  rw [op] at pathTest
  have live : Active domain v t pc m := active.put _ _ (by decide)
  by_cases path : v 12 = 7
  · rw [if_pos path] at pathTest ⊢
    exact ⟨_, _, live, next.then_tail image (by decide) pathTest⟩
  rw [if_neg path] at pathTest ⊢
  have last := next.then_tail image (by decide) pathTest
  let u := put t 10 1
  have hashTest : runSegment (loadLinked text 0) rv 2 (start+21) t =
      if t 12 ≠ 1 then .tail (address (start+353)) u else .tail (address (start+23)) u :=
    code.hashTag rv t
  rw [show t 12 = v 12 from op] at hashTest
  refine ⟨fuel+1+2+2, u, live.put _ _ (by decide), ?_⟩
  split <;> rename_i h
  · rw [if_pos h] at hashTest
    exact last.then_tail image (by decide) hashTest
  rw [if_neg h] at hashTest
  exact last.then_tail image (by decide) hashTest

theorem SelectCode.chain (code : SelectCode (loadLinked text 0) start byte operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12)
    (kind : v 12 = 14) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+108) ∧
      u 10 = v 10 ∧ u 11 = v 11 ∧ u 12 = base v+32 ∧
      Link.AtPC text domain s n operand u m := by
  obtain ⟨_, _, current, ready⟩ := code.route image hit active cmp op
  rw [kind] at ready
  exact code.chainOperand.enter image ready current (by decide)

theorem SelectCode.path (code : SelectCode (loadLinked text 0) start byte operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12)
    (kind : v 12 = 7) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+50) ∧
      u 10 = v 10 ∧ u 11 = v 11 ∧ u 12 = base v+1192 ∧
      Link.AtPC text domain s n operand u m := by
  obtain ⟨_, _, current, ready⟩ := code.route image hit active cmp op
  rw [kind] at ready
  exact code.pathOperand.enter image ready current (by decide)

theorem SelectCode.hash (code : SelectCode (loadLinked text 0) start byte operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+18) w m)
    (active : Active domain v w pc m) (cmp : w 11 = 14) (op : w 12 = v 12)
    (kind : v 12 = 1) (packed : BaseOp.Packed domain v m) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+29) ∧ u 10 = v 11 ∧
      u 11 = base v+168 ∧ Link.AtPC text domain s n byte u m := by
  obtain ⟨n, t, current, ready⟩ := code.route image hit active cmp op
  rw [kind] at ready
  let pool := readLE m 8 (v 10+352)
  have next : Link.AtPC text domain s (n+2) (start+25) (put t 10 pool) m := by
    apply ready.then_segment image (by decide)
    change Link.Reaches _ (runSegment _ _ _ (start+23) _) _ _
    rw [code.packed, current.machine, show rv.plus (v 10) 352 = v 10+352 from
      Nat.mod_eq_of_lt (by have := packed.room; omega)]
    refine Link.Reaches.load packed.mapped (rfl : readLE m 8 (v 10+352) = pool) ?_
    dsimp only
    rw [if_neg (show pool ≠ 0 from packed.pool)]
    exact Link.Reaches.tail _ _ _ _
  exact (current.put 10 pool (by decide)).enterByte code.hashByte image next (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
