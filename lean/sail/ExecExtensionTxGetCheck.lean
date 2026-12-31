import ExecExtensionTxGetCharge

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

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

variable {writer : Nat} {values : UInt8 → Option Bytes}


def accept (work : Work) (xs : Bytes) : Option Bytes :=
  if 520 < xs.length then none else
    if VM.units xs.length ≤ work.remaining.toNat then some xs else none

def balance (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 11 left) 10 (op.plus (w 13) 7)
  put t 10 (op.right (t 10) 3)

theorem Code.funds (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+31) w a) (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index a work)
    (returned : Returned domain a (base v+8) data xs) (found : tx.value (v 13) index = some xs)
    (size : w 13 = xs.length) (small : ¬520 < xs.length) :
    Prepared text domain v pc p len start writer data m work bs (accept work xs) s := by
  let t := balance rv w work.remaining.toNat
  have fields (op : Alu) (left : Nat) :
      balance op w left 10 = op.right (op.plus (w 13) 7) 3 ∧
      balance op w left 11 = left ∧ balance op w left 13 = w 13 := ⟨rfl,rfl,rfl⟩
  have fee : t 10 = VM.units xs.length := by
    unfold t
    rw [(fields rv _).1,size,show rv.plus xs.length 7 = xs.length+7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  obtain ⟨_,off,_,mapped⟩ := meter access.machine
  have step : Link.AtPC text domain s (fuel+4)
      (if VM.units xs.length ≤ work.remaining.toNat then start+37 else start+35) t a := by
    apply hit.then_segment image (by decide)
    rw [code.budget,live.machine,off]
    refine Link.Reaches.load mapped access.machine.left ?_
    change Link.Reaches _ (if work.remaining.toNat ≥ t 10 then _ else _) _ _
    rw [fee]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := by
    unfold t balance
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .refl _
  rw [accept,if_neg small]
  split
  · rename_i enough
    rw [if_pos enough] at step
    exact code.pay image step (live.after held) access returned found
      ((fields rv _).2.2.trans size) fee (fields rv _).2.1 enough
  rename_i short
  rw [if_neg short] at step
  exact code.failure image (step.then_tail image (by decide) (code.reject t))
    (live.after (held.trans (.put_reg t 10 0 rfl))) rfl

theorem Code.check (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+28) w a) (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index a work)
    (returned : Returned domain a (base v+8) data xs) (found : tx.value (v 13) index = some xs)
    (zero : w 10 = 0) :
    Prepared text domain v pc p len start writer data m work bs (accept work xs) s := by
  let t := put (put w 13 xs.length) 11 520
  have top : base v+64 = v 2 := live.stack.top
  have := live.fits
  have next : Link.AtPC text domain s (fuel+3)
      (if 520 < xs.length then start+47 else start+31) t a := by
    apply hit.then_segment image (by decide)
    rw [code.size,live.sp,show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (live.stack.range (n := 8) (i := base v+16)
      (by change base v-48 ≤ _; omega) (by omega)) returned.size ?_
    change Link.Reaches _ (if 520 < xs.length then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := (Preserved.put_reg w 13 xs.length rfl).trans (.put_reg _ 11 520 rfl)
  by_cases long : 520 < xs.length
  · rw [if_pos long] at next
    rw [accept,if_pos long]
    exact code.failure image next (live.after held) zero
  rw [if_neg long] at next
  exact code.funds image next (live.after held) access returned found rfl long

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
