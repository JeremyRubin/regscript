import ExecExtensionLoadPathCharge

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


theorem Code.checked (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+364) w a)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (found : tx.value 256 index = some xs) (span : Returned domain a (base v+1240) data xs) :
    Link.ThroughMemory text domain
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  obtain ⟨limit,aligned⟩ := pathBytes found
  have := live.stack.top
  have := live.stack.fits 2
  let t := put (put w 12 xs.length) 11 4096
  have next : Link.AtPC text domain s (fuel+3) (start+367) t a := by
    apply hit.then_segment image (by decide)
    rw [code.size,live.sp,show rv.plus (base v) 1248 = base v+1248 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.size ?_
    change Link.Reaches _ (if 4096 < xs.length then _ else _) _ _
    rw [if_neg (Nat.not_lt.mpr limit)]
    exact Link.Reaches.tail _ _ _ _
  have mod : rv.mask (t 12) 31 = 0 := (Nat.and_two_pow_sub_one_eq_mod xs.length 5).trans aligned
  have step := code.aligned rv t
  dsimp only at step
  rw [mod,show put t 11 0 11 = 0 from rfl,if_neg (by decide)] at step
  have held : Preserved w (put t 11 0) :=
    ((Preserved.put_reg w 12 xs.length rfl).trans (.put_reg _ 11 4096 rfl)).trans
      (.put_reg t 11 0 rfl)
  exact code.funds image (next.then_tail image (by decide) step) (live.after held)
    plan valid fixed found span rfl

theorem Code.ask (code : Code (loadLinked text 0) start byte word) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+356) w a)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (target : w 14 = address tx.target) (pointer : w 10 = table)
    (input : readLE a 8 (base v+192) = index) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  have top := live.stack.top
  have := live.stack.fits 2
  have sp := live.sp
  obtain ⟨call,present⟩ := Callback.pathCall code w
  have host := (plan.current live.toFrame live.same).2
  have available := (plan.span valid fixed).keep (a := a) live.same
  refine Callback.invoke (site := Callback.path start) image hit call present host pointer target
    (by change w 2+192 < _; omega)
    (by
      change Mapped domain 8 (w 2+192)
      exact fun k lo hi => live.stack.mapped k (by omega) (by omega))
    (by rw [sp]; exact input) (by change base v+1240 ≤ w 2+1240; omega)
    (by change w 2+1240+16 ≤ base v+1256; omega) (by omega)
    (by
      change Mapped domain 16 (w 2+1240)
      exact fun k lo hi => live.stack.mapped k (by omega) (by omega))
    available ?_
  intro cpu done
  let z := response tx 256 index data (w 2+1240) a
  have saved {t : Registers} (regs : Restores w t) :
      Live domain v t pc (pool + 24 * id.toNat) m z :=
    live.keep regs (fun k away => response.keep (by unfold scratch at away; omega))
  refine Callback.restore done ?_ ?_
  · intro missing t regs zero fail
    have none : result tx id banks index b work = none := by simp [result,guard,valid,fixed,missing]
    rw [none]
    exact .done ⟨_,t,z,(saved regs).toFrame,zero,fail,(saved regs).same⟩
  intro xs found t regs zero ready returned
  have result : Returned domain z (base v+1240) data xs := by
    change Returned domain z (w 2+1240) data xs at returned
    rw [sp] at returned
    exact returned
  exact code.checked image ready (saved regs) plan valid fixed found result

theorem Code.query (code : Code (loadLinked text 0) start byte word) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+353) w a)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (input : readLE m 8 (base v+192) = index) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  obtain ⟨machine,host⟩ := plan.current live.toFrame live.same
  have := machine.room
  obtain ⟨offset,_,mapped,_,nonnull,_⟩ := host.addresses
  let t := put (put w 10 table) 14 (address tx.target)
  have next : Link.AtPC text domain s (fuel+3) (start+356) t a := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,live.machine,show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega)) host.pointer ?_
    rw [offset]
    refine Link.Reaches.load mapped host.callback ?_
    dsimp only
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := (Preserved.put_reg w 10 table rfl).trans (.put_reg _ 14 (address tx.target) rfl)
  exact code.ask image next (live.after held) plan valid fixed rfl rfl
    ((read_same 8 (base v+192) (fun k lo hi => live.same k (Or.inl (by omega)))).trans input)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
