import ExecPolicyVerifyCharge

/-! Follow the policy call and operand tail jump. The policy frame
  and its saved machine and kind survive the reader update. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

structure VerifyCall (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (sel : UInt8) (m : RAM) : Prop extends Frame domain v t pc m where
  args : SourceOp.Args t (policy+144) sel
  machine : t 10 = v 10
  out : t 12 = base v+16
  savedMachine : t 8 = v 10
  kind : t 18 = 19

theorem VerifyCode.fetch (code : VerifyCode (loadLinked text 0) policy operand)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+139) w m)
    (active : Active domain v w pc m) (kind : v 12 = 19)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    let a := OperandReader.advance (v 11) len (sel::bs) 1 m
    ∃ t, VerifyCall domain v t pc policy sel a ∧
      Link.AtPC text domain s (fuel+5+3+5+2) source t a := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  let args := put (verifyArgs rv w) 1 (address (policy+144))
  have start : Link.AtPC text domain s (fuel+5) operand args m :=
    hit.then_tail image (by decide) setup
  have := active.stack.top
  have := active.stack.fits 2
  have out : args 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have machine : args 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have rd : args 11 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have frame : Frame domain v args pc m := by
    unfold args verifyArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, kept, current, selector, dest, next⟩ := reader.enter image start
    (by rw [rd]; exact header) wire (sel := sel) (bs := bs) (by rw [rd]; exact input)
  rw [rd] at next
  have ptr := current.trans machine
  have span := dest.trans out
  refine ⟨t, ⟨frame.keep kept ?_, ⟨kept 1 rfl, code.room, selector,
    by rw [ptr]; exact room, by omega⟩, ptr, span, (kept 8 rfl).trans active.machine,
    (kept 18 rfl).trans (active.kind.trans kind)⟩, next⟩
  exact fun k lo hi => store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
