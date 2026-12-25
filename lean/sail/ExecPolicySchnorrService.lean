import Link.ServiceCall
import ExecPolicySchnorrInvoke
import ExecPolicySchnorrReturn

/-! Run the callback using the same active domain and three byte
  strings as the interpreter. Only two scratch slots may change. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel table cost target user key sig msg : Nat} {work : Work}
variable {h : Link.Services} {d : VM.Domain} {pk signature message : Bytes} {putBool : Nat}

def Changes (v : Registers) (a m : RAM) : Prop :=
  ∀ i, (i < base v ∨ base v+8 ≤ i) → i ≠ base v+543 → a i = m i

def Result (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc policy putBool : Nat)
    (m : RAM) (reply : Option Bool) (back : Cpu) : Prop :=
  ∃ a, Changes v a m ∧
    match reply with
    | none => Answer text domain back v pc a false
    | some bit => Unary.AtPut text domain back v pc policy putBool a bit

theorem ReturnCode.service (code : ReturnCode (loadLinked text 0) policy)
    (unary : Unary.Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel h.schnorrPC w (argument v m))
    (live : Active domain v w pc (argument v m))
    (args : Request v w (argument v m) policy h.user key sig msg (VM.schnorrParams d).1)
    (curve : Link.Curve domain (argument v m) (v 10+328) d)
    (keyBytes : SourceOp.Borrow domain (argument v m) key pk)
    (sigBytes : SourceOp.Borrow domain (argument v m) sig signature)
    (msgBytes : SourceOp.Borrow domain (argument v m) msg message)
    (k : pk.length = (VM.schnorrParams d).1) (l : signature.length = 2*(VM.schnorrParams d).1)
    (q : message.length = 32) :
    Link.ThroughServices text domain h
      (Result text domain v pc policy putBool m (h.schnorr d pk signature message)) s := by
  have call : Link.ServiceCall h domain w (argument v m) (policy+1126) h.schnorrPC
      (h.schnorr d pk signature message).isSome
      (Link.predicateRAM (argument v m) (base v+543) (h.schnorr d pk signature message)) := by
    refine .checkSignature args.link args.context ?_ ?_ (args.pkLen.trans k.symm)
      ?_ (args.sigLen.trans l.symm) ?_ (args.msgLen.trans q.symm) ?_ args.output ?_
    · rw [args.curve]; exact curve
    · rw [args.pk]; exact keyBytes
    · rw [args.signature]; exact sigBytes
    · rw [args.message]; exact msgBytes
    · rw [live.sp]
      exact fun i lo hi => live.stack.mapped i lo (by omega)
    exact fun i lo hi => live.stack.mapped i (by omega) (by omega)
  apply Link.ThroughServices.call hit call
  intro back t a ready covered held status legal
  have active := resume (a := a) live held (fun i lo _ => legal.1 i (by omega))
  refine .done ⟨a,?_,code.run unary layout image ready covered active status legal.2⟩
  exact fun i away ne => (legal.1 i ne).trans (store_outside _ _ _ _ _ away)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
