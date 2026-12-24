import PolicyEntry

/-! Return all three scanner outcomes through the shared spill slots.
  A continuing step exposes the exact unread suffix. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Exit (text : List Nat) (start : Nat) : Prop where
  image : Link.Image text
  pop : Link.Epilogue (loadLinked text 0) (start+22) 32 slots
  taken : ∀ op w, runSegment (loadLinked text 0) op 1 (start+20) w =
    .tail (address (start+21)) (put w 12 (op.plus (w 10) 0))
  result : ∀ op w, runSegment (loadLinked text 0) op 1 (start+21) w =
    .tail (address (start+22)) (put w 10 (op.plus (w 12) 0))
  fail : ∀ op w, runSegment (loadLinked text 0) op 2 (start+61) w =
    .tail (address (start+21)) (put w 12 (op.plus 0 0))

def Reply (v : Registers) (p len : Nat) (a : RAM) (status : Nat) : Option Wire.Frame → Prop
  | none => status = 0
  | some .success => status = 2
  | some (.op _ rest) => status = 1 ∧ OperandReader (v 10) p len a rest
  | _ => False

def Done (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc p len : Nat) (m : RAM) (frame : Option Wire.Frame) :=
  ∃ cost t a, Preserved v t ∧ Kept v a m ∧ Reply v p len a (t 10) frame ∧
    Link.AtPC text domain s cost pc t a

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {s0 k : Nat} {frame : Option Wire.Frame}

theorem Reply.small (ok : Reply v p len a k frame) : k < 2^64 := by
  cases frame with
  | none => change k = 0 at ok; omega
  | some f => cases f <;> simp only [Reply] at ok <;> omega

theorem Exit.finish (code : Exit text start)
    (hit : Link.AtPC text domain s fuel (start+21) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (ok : Reply v p len a (w 12) frame) :
    Done text domain s v pc p len m frame := by
  have last := hit.then_tail code.image (by decide) (code.result rv w)
  obtain ⟨t, abi, out, path⟩ := (h.write 10 _ (by decide)).finish code.image code.pop r last
  change t 10 = rv.plus (w 12) 0 at out
  rw [show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt ok.small] at out
  exact ⟨_, t, a, abi, h.kept, out.symm ▸ ok, path⟩

theorem Exit.reject (code : Exit text start)
    (hit : Link.AtPC text domain s fuel (start+61) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc) :
    Done text domain s v pc p len m none :=
  code.finish (hit.then_tail code.image (by decide) (code.fail rv w))
    (h.write 12 _ (by decide)) r rfl

theorem Exit.afterTake (code : Exit text start)
    (hit : Link.AtPC text domain s fuel (start+20) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (ok : Reply v p len a (w 10) frame) :
    Done text domain s v pc p len m frame := by
  have step := hit.then_tail code.image (by decide) (code.taken rv w)
  apply code.finish step (h.write 12 _ (by decide)) r
  change Reply v p len a (rv.plus (w 10) 0) frame
  rw [show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt ok.small]
  exact ok

theorem Done.prefix {pre : List UInt8}
    (out : Done text domain s v pc p len m (Wire.fixed k bs)) :
    Done text domain s v pc p len m (Wire.fixed (pre.length + k) (pre ++ bs)) := by
  rw [Wire.CPolicyFrame.fixed_prefix] at out ⊢
  rw [List.length_append, ← List.drop_drop, List.drop_left]
  split at out
  · rw [if_pos (by omega)]
    obtain ⟨cost, t, a, abi, kept, ok, hit⟩ := out
    exact ⟨cost, t, a, abi, kept, ok, hit⟩
  rw [if_neg (by omega)]
  exact out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
