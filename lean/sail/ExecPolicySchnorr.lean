import ExecPolicySchnorrLengths
import ExecPolicySchnorrDebit
import ExecPolicySchnorrAccess

/-! Compose the linked length checks, fee, debit, indirect call and
  predicate branch. Only an affordable, well-shaped request calls out. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel table cost target user key sig msg : Nat} {work : Work}

variable {h : Link.Services} {d : VM.Domain} {pk signature message : Bytes}
  {putBool p offset : Nat}

open VM (schnorrParams)

structure Code (code : List Insn) (policy putBool : Nat) : Prop where
  lengths : LengthCode code policy
  price : SchnorrPrice.Code code policy
  call : CallCode code policy
  ret : ReturnCode code policy
  unary : Unary.Code code policy putBool

theorem Code.run (code : Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+552) w m)
    (live : Active domain v w pc m) (state : VerifyMachine domain v m work)
    (keySpan : Pair.Span domain v m 16 key pk) (keySafe : Pair.Retained v key pk)
    (sigSpan : Pair.Span domain v m 560 sig signature) (sigSafe : Pair.Retained v sig signature)
    (msgSpan : Pair.Span domain v m 544 msg message) (msgSafe : Pair.Retained v msg message)
    (access : Access text domain h v m d table) :
    let width := (schnorrParams d).1
    let cost := (schnorrParams d).2
    if pk.length ≠ width ∨ signature.length ≠ 2*width ∨ message.length ≠ 32 then
      Answer text domain s v pc m false
    else if work.remaining.toNat < cost then Answer text domain s v pc m false
    else Link.ThroughServices text domain h
      (Result text domain v pc policy putBool (receipt v m (bodyCost work cost))
        (h.schnorr d pk signature message)) s := by
  have bound := access.curve.bound
  have lengths := code.lengths.run layout image hit live state keySpan sigSpan msgSpan
    access.curve.width bound
  dsimp only
  split <;> rename_i lengthsOk
  · rw [if_pos lengthsOk] at lengths
    exact lengths
  rw [if_neg lengthsOk] at lengths
  obtain ⟨u,entered,width,twice,other,price⟩ := lengths
  have charged := code.price.run layout image price entered state access.tag width twice bound
  split <;> rename_i short
  · rw [if_pos short] at charged
    exact charged
  rw [if_neg short] at charged
  obtain ⟨_,_,ready,amount,left,keepKey,keepSig,debit⟩ := charged
  obtain ⟨_,paid,ptr,k,l,next⟩ := code.call.debit image debit ready state amount left
    (Nat.le_of_not_gt short) access.ptr
  let fee := bodyCost work (schnorrParams d).2
  obtain ⟨ctx,service⟩ := access.loaded fee
  have room := access.room
  have lookup := code.call.lookup layout image next paid ptr (by omega)
    (fun i lo hi => access.mapped i (by omega) (by omega)) service
  have installed : address h.schnorrPC ≠ 0 := by unfold address origin; omega
  rw [if_neg installed] at lookup
  obtain ⟨_,loaded,fn,addr,k',l',invoke⟩ := lookup
  have top := live.stack.top
  have above := state.above
  have first := keySpan.paid top above (by decide) fee
  have second := sigSpan.paid top above (by decide) fee
  have third := msgSpan.paid top above (by decide) fee
  obtain ⟨_,frame,args,call⟩ := code.call.invoke image invoke loaded state.room
    (k'.trans (k.trans (keepKey.trans width))) (l'.trans (l.trans (keepSig.trans other)))
    addr (by omega) (fun i lo hi => access.mapped i lo (by omega)) ctx
    first.pointer second.pointer third.pointer fn access.external
  exact code.ret.service code.unary layout image call frame args (access.view top above fee)
    (borrowed first keySafe top) (borrowed second sigSafe top) (borrowed third msgSafe top)
    (by apply Classical.byContradiction; intro bad; exact lengthsOk (.inl bad))
    (by apply Classical.byContradiction; intro bad; exact lengthsOk (.inr (.inl bad)))
    (by apply Classical.byContradiction; intro bad; exact lengthsOk (.inr (.inr bad)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
