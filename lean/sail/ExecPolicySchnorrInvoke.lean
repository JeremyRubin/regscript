import ExecPolicySchnorrCallCode
import Link.Host

/-! The indirect jump passes the three distinct span descriptors in
  a2 through a7 and the Boolean output pointer on the stack. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel table cost target user key sig msg : Nat} {work : Work}

def argument (v : Registers) (m : RAM) := storeLE m 8 (base v) (base v+543)

structure Request (v t : Registers) (a : RAM) (policy user key sig msg width : Nat) : Prop where
  link : t 1 = address (policy+1126)
  context : t 10 = user
  curve : t 11 = v 10+328
  pk : t 12 = key
  pkLen : t 13 = width
  signature : t 14 = sig
  sigLen : t 15 = 2*width
  message : t 16 = msg
  msgLen : t 17 = 32
  output : readLE a 8 (t 2) = base v+543

private theorem requestFields (op : Alu) (w : Registers) (user key sig msg policy : Nat) :
    let t := requestRegs op w user key sig msg policy
    Restores w t ∧ t 1 = address (policy+1126) ∧ t 10 = user ∧ t 11 = op.plus (w 8) 328 ∧
    t 12 = key ∧ t 13 = w 13 ∧ t 14 = sig ∧ t 15 = w 15 ∧ t 16 = msg ∧ t 17 = op.plus 0 32 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let a := put (put (put (put w 10 user) 12 key) 14 sig) 16 msg
  let b := put (put a 11 (op.plus (w 8) 328)) 5 (op.plus (w 2) 543)
  have kept : Preserved w (put b 17 (op.plus 0 32)) := by
    unfold b a
    iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact fun i ne quiet => (if_neg ne).trans (kept i quiet)

theorem resume (active : Active domain v w pc m) (held : Restores w t)
    (same : ∀ i, base v+576 ≤ i → i < v 2 → a i = m i) :
    Active domain v t pc a := by
  have := active.stack.top
  refine ⟨⟨active.stack,(held 2 (by decide) rfl).trans active.sp,?_,?_⟩,
    (held 8 (by decide) rfl).trans active.machine,(held 9 (by decide) rfl).trans active.dest,
    (held 18 (by decide) rfl).trans active.kind,(held 19 (by decide) rfl).trans active.reader⟩
  · intro i quiet sp outside
    exact (held i (by rintro rfl; exact outside (by decide)) quiet).trans
      (active.fixed i quiet sp outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (active.stored x mem)

variable {width : Nat}

theorem CallCode.invoke (code : CallCode (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1117) w m) (live : Active domain v w pc m)
    (machine : v 10+360 ≤ 2^64) (pkLen : w 13 = width) (sigLen : w 15 = 2*width)
    (ptr : w 12 = table) (room : table < 2^64) (mapped : Mapped domain 8 table)
    (context : readLE m 8 table = user) (pk : readLE m 8 (base v+16) = key)
    (signature : readLE m 8 (base v+560) = sig) (message : readLE m 8 (base v+544) = msg)
    (callback : w 6 = address target) (outside : (loadLinked text 0).length ≤ target) :
    ∃ t, Active domain v t pc (argument v m) ∧
      Request v t (argument v m) policy user key sig msg width ∧
      Link.AtPC text domain s (fuel+9) target t (argument v m) := by
  have top := live.stack.top
  have bound := live.stack.fits 2
  have addr (i : Nat) (small : i ≤ 560) : rv.plus (w 2) i = base v + i := by
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨held,link,ctx,curve,k,x,l,y,q,z⟩ := requestFields rv w user key sig msg policy
  have entered := resume (a := argument v m) live held
    (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  rw [live.machine,show rv.plus (v 10) 328 = v 10+328 from Nat.mod_eq_of_lt (by omega)] at curve
  refine ⟨_,entered,⟨link,ctx,curve,k,x.trans pkLen,l,y.trans sigLen,q,z,?_⟩,?_⟩
  · rw [entered.sp]
    exact read_store _ _ _ _ (by omega)
  have fits : address target < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs 5
    change word.toNat = w 6 at eq
    rw [← callback, ← eq]
    exact word.isLt
  have align : address target % 4 = 0 := by unfold address origin; omega
  have external : ¬ (origin ≤ address target ∧ address target < address (loadLinked text 0).length) := by
    unfold address
    omega
  apply hit.then_segment image (by decide)
  rw [code.call,ptr,show rv.plus table 0 = table from Nat.mod_eq_of_lt room,addr 16 (by decide),
    addr 560 (by decide),addr 544 (by decide),addr 0 (by decide),addr 543 (by decide),
    callback,target_aligned fits align]
  refine Link.Reaches.load mapped context ?_
  refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) pk ?_
  refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) signature ?_
  refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) message ?_
  refine Link.Reaches.store rfl ?_
  rw [dispatch, if_neg (fun ne => ne align), if_neg external]
  rw [Nat.add_zero, argument]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
