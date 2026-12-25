import ExecPolicyCurveExplicitCode
import Link.ServiceCall

/-! An unavailable domain callback rejects after charging. When present,
  the request borrows the descriptor and saves its pointer and length
  in callee-saved registers for the return path. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

theorem ExplicitCode.lookup (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+455) w m) (live : Live domain v w pc m)
    (ptr : w 12 = table) (room : table+56 < 2^64) (mapped : Mapped domain 8 (table+56))
    (service : readLE m 8 (table+56) = target) :
    if target = 0 then Answer text domain s v pc m false
    else ∃ t, Live domain v t pc m ∧ t 9 = w 9 ∧ t 18 = w 18 ∧
      t 11 = w 11 ∧ t 12 = table ∧ t 13 = target ∧
      Link.AtPC text domain s (fuel+2) (policy+457) t m := by
  let t := put w 13 target
  have held : Live domain v t pc m := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  have next : Link.AtPC text domain s (fuel+2)
      (if target = 0 then policy+987 else policy+457) t m := by
    apply hit.then_segment image (by decide)
    rw [code.query, ptr, show rv.plus table 56 = table+56 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load mapped service ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rw [if_pos (by assumption)] at next
    exact held.toFrame.abort layout image next
  rw [if_neg (by assumption)] at next
  exact ⟨t, held, rfl, rfl, rfl, ptr, rfl, next⟩

structure Request (w : Registers) (policy user ptr size : Nat) : Prop where
  link : w 1 = address (policy+463)
  context : w 10 = user
  data : w 11 = ptr
  length : w 12 = size
  savedData : w 9 = ptr
  savedLength : w 18 = size

private theorem domainRegs.regs (op : Alu) (w : Registers) (user policy : Nat) :
    let t := domainRegs op w user policy
    let pos := op.plus (w 11) (w 9)
    let len := op.plus (w 18) 1
    t 1 = address (policy+463) ∧ t 10 = user ∧ t 11 = op.plus pos 0 ∧ t 12 = op.plus len 0 ∧
      t 9 = pos ∧ t 18 = len := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Live.domainRegs (live : Live domain v w pc m) (op : Alu) (user policy : Nat) :
    Live domain v (Curve.domainRegs op w user policy) pc m := by
  refine ⟨?_, live.machine, live.reader⟩
  unfold Curve.domainRegs
  iterate 6 refine Frame.put ?_ _ _ (by decide)
  exact live.toFrame

theorem ExplicitCode.invoke {start size : Nat}
    (code : ExplicitCode (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+457) w m) (live : Live domain v w pc m)
    (pos : w 9 = start) (length : w 18 = size) (input : w 11 = p)
    (fits : p+start+size+1 < 2^64)
    (ptr : w 12 = table) (room : table < 2^64) (mapped : Mapped domain 8 table)
    (context : readLE m 8 table = user)
    (callback : w 13 = address target) (outside : (loadLinked text 0).length ≤ target) :
    ∃ t, Live domain v t pc m ∧ Request t policy user (p+start) (size+1) ∧
      Link.AtPC text domain s (fuel+6) target t m := by
  obtain ⟨link, ctx, data, len, save, count⟩ := domainRegs.regs rv w user policy
  rw [input, pos, show rv.plus p start = p+start from Nat.mod_eq_of_lt (by omega)] at save data
  rw [length, show rv.plus size 1 = size+1 from Nat.mod_eq_of_lt (by omega)] at count len
  refine ⟨_, live.domainRegs rv user policy, ⟨link, ctx, data.trans (Nat.mod_eq_of_lt (by omega)),
    len.trans (Nat.mod_eq_of_lt (by omega)), save, count⟩, ?_⟩
  have bound : address target < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs 12
    change word.toNat = w 13 at eq
    rw [← callback, ← eq]
    exact word.isLt
  have align : address target % 4 = 0 := by unfold address origin; omega
  have external : ¬ (origin ≤ address target ∧ address target < address (loadLinked text 0).length) := by
    unfold address
    omega
  apply hit.then_segment image (by decide)
  rw [code.request, ptr, show rv.plus table 0 = table from Nat.mod_eq_of_lt room,
    callback, target_aligned bound align]
  refine Link.Reaches.load mapped context ?_
  rw [dispatch, if_neg (fun ne => ne align), if_neg external]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
