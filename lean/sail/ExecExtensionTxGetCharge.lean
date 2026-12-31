import ExecExtensionTxGetFrame
import ExecExtensionCost

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 1024
set_option maxHeartbeats 320000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {writer : Nat} {values : UInt8 → Option Bytes}


structure Access (text : List Nat) (domain : Nat → Prop) (tx : Link.Transaction)
    (v : Registers) (p len table data index : Nat) (m : RAM) (work : Work) : Prop where
  machine : PolicyOp.VerifyMachine domain v m work
  reader : Reader domain v p len
  separate : v 10+352 ≤ v 11 ∨ v 11+24 ≤ v 10
  program : v 10+352 ≤ p ∨ p+len ≤ v 10
  host : Table text domain tx (v 10) table m
  stack : table+88 ≤ v 2-112 ∨ v 2 ≤ table
  header : table+88 ≤ v 11 ∨ v 11+24 ≤ table
  span : Storage domain (v 10) (v 2-112) (v 2) data m (tx.value (v 13) index)
  cursor : ∀ xs, tx.value (v 13) index = some xs → data+xs.length ≤ v 11+16 ∨ v 11+24 ≤ data

theorem Access.current (h : Access text domain tx v p len table data index m work)
    (same : Scope v a m) :
    Access text domain tx v p len table data index a work := by
  have := h.machine.above
  have := h.separate
  have := h.header
  have := h.stack
  refine {h with
    machine := h.machine.keep (fun k lo hi => same k (by omega) (by omega))
    host := h.host.keep (fun k lo hi => same k (by omega) (by omega))
      (fun k lo hi => same k (by omega) (by omega))
    span := {h.span with span := ?_} }
  intro xs found
  have := h.span.separate xs found
  have := h.cursor xs found
  exact (h.span.span xs found).keep (fun k lo hi => same k (by omega) (by omega))

def writeArgs (op : Alu) (w : Registers) (spent data : Nat) :=
  put (put (charged op w spent data) 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0)

theorem Code.payment (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+38) w a)
    (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index a work)
    (returned : Returned domain a (base v+8) data xs)
    (priceArg : w 10 = VM.units xs.length)
    (left : w 11 = work.remaining.toNat) (ok : VM.units xs.length ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+8) (start+46) (writeArgs rv w work.spent.toNat data)
      (receipt v a (bodyCost work (VM.units xs.length))) := by
  let cost := bodyCost work (VM.units xs.length)
  let z := receipt v a cost
  let t := writeArgs rv w work.spent.toNat data
  have := live.stack.top
  have := live.fits
  obtain ⟨spent,remain,mapped,_⟩ := meter access.machine
  obtain ⟨debit,credit⟩ := price priceArg left ok
  have ready : Link.AtPC text domain s (fuel+8) (start+46) t z := by
    apply hit.then_segment image (by decide)
    rw [code.charge,
      show rv.plus (w 9) 16 = v 10+16 by rw [live.machine,spent],
      show rv.plus (w 9) 20 = v 10+20 by rw [live.machine,remain]]
    refine Link.Reaches.load mapped access.machine.spent ?_
    rw [live.sp,show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt
      (by unfold base; omega)]
    refine Link.Reaches.load (live.stack.range (n := 8) (i := base v+8) (by unfold base; omega)
      (by unfold base; omega)) returned.ptr ?_
    have fields (op : Alu) :
        let r := charged op w work.spent.toNat data
        r 10 = op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
        r 11 = op.subWord (w 11) (w 10) := ⟨rfl,rfl⟩
    obtain ⟨spend,balance⟩ := fields rv
    dsimp only
    rw [spend,balance]
    refine Link.Reaches.store debit (Link.Reaches.store credit ?_)
    exact Link.Reaches.tail domain (address (start+46)) t z
  exact ready

theorem Code.pay (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+38) w a)
    (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index a work)
    (returned : Returned domain a (base v+8) data xs)
    (found : tx.value (v 13) index = some xs)
    (size : w 13 = xs.length) (priceArg : w 10 = VM.units xs.length)
    (left : w 11 = work.remaining.toNat) (ok : VM.units xs.length ≤ work.remaining.toNat) :
    Prepared text domain v pc p len start writer data m work bs (some xs) s := by
  let cost := bodyCost work (VM.units xs.length)
  let z := receipt v a cost
  let t := writeArgs rv w work.spent.toNat data
  have := access.machine.above
  have ready := code.payment image hit live access returned priceArg left ok
  let u := put t 1 (address (start+48))
  have call := ready.then_tail image (by decide) (Replay.direct_call code.commit _)
  have frame : Nested.Frame domain v u 64 pc a := by
    unfold u t writeArgs charged
    iterate 7 refine Nested.Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have current : Nested.Frame domain v u 64 pc z :=
    frame.keep (.refl _) (fun i lo hi => receipt_outside _ _ _ _ (by omega))
  have := access.program
  have := access.separate
  have argument : u 10 = v 10 := (Nat.mod_eq_of_lt (hit.fits 9 (by decide))).trans live.machine
  have dst : u 11 = v 12 := (Nat.mod_eq_of_lt (hit.fits 8 (by decide))).trans live.destination
  have fields (op : Alu) :
      let u' := put (writeArgs op w work.spent.toNat data) 1 (address (start+48))
      u' 12 = data ∧ u' 13 = w 13 := ⟨rfl,rfl⟩
  exact ⟨u,z,fun k away cur => paidEq v cost (live.same k away cur),
    live.data.keep (fun k inside => receipt_outside _ _ _ _ (by omega)),
    current, live.fits,rfl,argument,dst,(fields rv).1,(fields rv).2.trans size,
    paidSpan v cost returned.value (access.span.meter xs found),_,call⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
