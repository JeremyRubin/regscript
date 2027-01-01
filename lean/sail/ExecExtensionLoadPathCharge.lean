import ExecExtensionLoadPathFinish

namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {arena banks pool rowPtr : Nat} {id : UInt8} {b : ReleaseDirectory.Bank}


theorem Plan.current (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (frame : Frame domain v w pc a) (same : ∀ i, scratch v i → a i = m i) :
    PolicyOp.VerifyMachine domain v a work ∧ Table text domain tx (v 10) table a := by
  have := plan.machine.above
  have := plan.separate
  have := frame.stack.top
  exact ⟨plan.machine.keep (fun k lo hi => same k (Or.inr (by omega))),
    plan.host.keep (fun k lo hi => same k (Or.inr (by omega))) (fun k lo hi => same k (by
      unfold scratch; omega))⟩

theorem Code.pay (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+387) w a)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (found : tx.value 256 index = some xs) (span : Returned domain a (base v+1240) data xs)
    (size : w 12 = xs.length) (cost : w 10 = VM.units xs.length)
    (left : w 11 = work.remaining.toNat) (enough : VM.units xs.length ≤ work.remaining.toNat) :
    Link.ThroughMemory text domain
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data (some xs)) s := by
  have current := (plan.current live.toFrame live.same).1
  have := current.above
  let t := charged rv w work.spent.toNat
  let fee := bodyCost work (VM.units xs.length)
  let z := receipt v a fee
  obtain ⟨spent,remain,mapped,_⟩ := meter current
  obtain ⟨debit,credit⟩ := price cost left enough
  have fields (op : Alu) :
      let r := charged op w work.spent.toNat
      r 10 = op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      r 11 = op.subWord (w 11) (w 10) ∧ r 12 = w 12 := ⟨rfl,rfl,rfl⟩
  obtain ⟨add,sub,len⟩ := fields rv
  have next : Link.AtPC text domain s (fuel+6)
      (if xs.length = 0 then start+542 else start+393) t z := by
    apply hit.then_segment image (by decide)
    rw [code.charge,live.machine,spent,remain]
    refine Link.Reaches.load mapped current.spent ?_
    dsimp only
    rw [add,sub]
    refine Link.Reaches.store debit (Link.Reaches.store credit ?_)
    rw [size]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := by
    unfold t charged
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .refl _
  have active : Context domain v t pc (pool + 24 * id.toNat) z :=
    live.toContext.keep (fun i _ q => held i q)
      (fun k lo hi => receipt_outside v a fee k (by omega))
  exact code.move image next active (plan.paid valid fixed live found span) (len.trans size)
    (fun i away => paidEq v fee (live.same i away))
    ((plan.span valid fixed).separate xs found)

theorem Code.funds (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+384) w a)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (found : tx.value 256 index = some xs) (span : Returned domain a (base v+1240) data xs)
    (size : w 12 = xs.length) :
    Link.ThroughMemory text domain
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  have current := (plan.current live.toFrame live.same).1
  obtain ⟨_,remain,_,mapped⟩ := meter current
  have aligned := (pathBytes found).2
  have cost : rv.right (w 12) 3 = VM.units xs.length := by
    rw [size]
    change xs.length >>> 3 = _
    rw [Nat.shiftRight_eq_div_pow]
    unfold VM.units
    omega
  let t := put (put w 11 work.remaining.toNat) 10 (VM.units xs.length)
  have held : Preserved w t := (Preserved.put_reg w 11 work.remaining.toNat rfl).trans
    (.put_reg _ 10 (VM.units xs.length) rfl)
  have next : Link.AtPC text domain s (fuel+3)
      (if work.remaining.toNat < VM.units xs.length then start+517 else start+387) t a := by
    apply hit.then_segment image (by decide)
    rw [code.budget,live.machine,remain]
    refine Link.Reaches.load mapped current.left ?_
    dsimp only
    rw [cost]
    change Link.Reaches _ (if work.remaining.toNat < VM.units xs.length then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases short : work.remaining.toNat < VM.units xs.length
  · rw [if_pos short] at next
    have failed : result tx id banks index b work = none := by
      simp [result,guard,valid,fixed,found,Nat.not_le.mpr short]
    rw [failed]
    exact .done (code.rejecting image next (live.after held).toFrame live.same)
  rw [if_neg short] at next
  have enough := Nat.le_of_not_gt short
  have ok : result tx id banks index b work = some xs := by
    simp [result,guard,valid,fixed,found,enough]
  rw [ok]
  exact code.pay image next (live.after held) plan valid fixed found span
    ((show t 12 = w 12 from rfl).trans size) rfl rfl enough

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
