import ExecPolicyEntry
import VerifierTake
import RegScript.RV.Transfer

/-! RES1 and RES2 both borrow one byte into a stack span. The
  rs_take leaf writes the span before advancing the reader. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel : Nat}

open Verifier

variable {take p len : Nat} {b : UInt8} {bs : List UInt8}

def spanArgs (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus 0 1)) 12 (op.plus (w 2) 16)) 10 (op.plus (w 19) 0)

structure Reserved (code : List Insn) (policy take : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+189) w =
    runSegment code op 2 (policy+192) (spanArgs op w)
  call : Replay.callTarget code (policy+192) = some (address take)
  back : ∀ op w, runSegment code op 1 (policy+194) w = .tail (address (policy+962)) w
  result : ∀ op w, runSegment code op 2 (policy+962) w =
    .tail (address (policy+988)) (put w 12 (op.plus (w 10) 0))

def taken (v : Registers) (m : RAM) (p len left : Nat) :=
  Take.after m (v 11) (base v+16) p (len-left) 1 left

theorem Reserved.takeByte (code : Reserved (loadLinked text 0) policy take)
    (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+189) w m)
    (active : Active domain v w pc m)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (input : OperandReader (v 11) p len m (b::bs)) :
    let a := taken v m p len (b::bs).length
    ∃ t, Frame domain v t pc a ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+23) (policy+194) t a := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  obtain ⟨_, steps, entry, ram⟩ := hit.then_tail leaf.toImage (by decide) setup
  let args := put (spanArgs rv w) 1 (address (policy+194))
  have := active.stack.top
  have := active.stack.fits 2
  have dst : args 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have reader : args 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have n : args 11 = 1 := rfl
  have link : args 1 = address (policy+194) := rfl
  have total := Nat.sub_add_cancel input.remaining
  obtain ⟨t, kept, result, _, run, ready, cover⟩ := verifier_take (r := args) leaf entry ram link
    (by rw [reader]; exact input.room) (by rw [dst]; omega)
    (show len-(b::bs).length+(b::bs).length < 2^64 by rw [total]; exact input.fits)
    (.inr (.inl (by rw [dst, reader]; omega))) (by rw [reader]; exact header)
    (data := p) (by rw [reader]; exact input.data) (by rw [reader, total]; exact input.size)
    (by rw [reader]; exact input.pos)
  rw [n, if_pos (by simp)] at result
  rw [reader, dst, n] at cover
  have frame : Frame domain v args pc m := by
    unfold args spanArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, frame.keep kept ?_, result, _, steps.append run, ready, cover⟩
  intro k lo hi
  exact Take.outside _ _ _ _ _ _ _ _ (by omega) (.inr (by omega))

theorem Reserved.finish (code : Reserved (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+194) w m)
    (frame : Frame domain v w pc m) (ok : w 10 = 1) :
    ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+12) pc t m := by
  have next := hit.then_tail image (by decide) (code.back rv w)
  have stop := next.then_tail image (by decide) (code.result rv w)
  obtain ⟨t, same, value, out⟩ :=
    (frame.put 12 (rv.plus (w 10) 0) (by decide)).finish layout image stop
  exact ⟨t, same, value.trans (by rw [ok]; rfl), out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
