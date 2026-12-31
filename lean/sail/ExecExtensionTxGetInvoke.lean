import ExecExtensionTxGetCheck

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


def payload (tx : Link.Transaction) (field index : Nat) (work : Work) :=
  (tx.value field index).bind (accept work)

theorem Code.ask (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+21) w a) (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index m work)
    (target : w 14 = address tx.target) (pointer : w 10 = table)
    (input : readLE a 8 (base v+24) = index) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v pc p len start writer data m work bs (payload tx (v 13) index work)) s := by
  have top : base v+64 = v 2 := live.stack.top
  have := live.fits
  have := live.stack.room
  have sp : w 2 = base v := live.sp
  have current := access.current live.same
  have field : rv.plus (w 18) 0 = v 13 :=
    (Nat.mod_eq_of_lt (hit.fits 18 (by decide))).trans live.field
  obtain ⟨call,present⟩ := Callback.txgetCall code field
  refine Callback.invoke image hit call present current.host pointer target
    (by change w 2+24 < _; omega)
    (live.stack.range (n := 8) (i := w 2+24) (by change base v-48 ≤ _; omega) (by omega))
    (by rw [sp]; exact input) (by change v 2-112 ≤ w 2+8; omega)
    (by change w 2+8+16 ≤ v 2; omega) (by omega)
    (live.stack.range (n := 16) (i := w 2+8) (by change base v-48 ≤ _; omega) (by omega))
    current.span ?_
  intro cpu done
  let z := response tx (v 13) index data (w 2+8) a
  have saved {t : Registers} (regs : Restores w t) : Live domain v t pc p len m z bs :=
    live.keep regs (fun k away => response.keep (by omega)) access.reader
  refine Callback.restore done ?_ ?_
  · intro missing t regs zero fail
    unfold payload
    rw [missing]
    exact .done (code.failure image fail (saved regs) zero)
  intro xs found t regs zero ready returned
  have active := saved regs
  have result : Returned domain z (base v+8) data xs := by
    change Returned domain z (w 2+8) data xs at returned
    rw [sp] at returned
    exact returned
  unfold payload
  rw [found]
  exact .done (code.check image ready active (access.current active.same) result found zero)

def clear (v : Registers) (a : RAM) :=
  storeLE (storeLE a 8 (base v+8) 0) 8 (base v+16) 0

theorem Code.query (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+16) w a) (live : Live domain v w pc p len m a bs)
    (access : Access text domain tx v p len table data index m work)
    (input : readLE a 8 (base v+24) = index) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v pc p len start writer data m work bs (payload tx (v 13) index work)) s := by
  have top : base v+64 = v 2 := live.stack.top
  have := live.fits
  have sp : w 2 = base v := live.sp
  have current := access.current live.same
  have := current.machine.room
  obtain ⟨offset,_,mapped,_,nonnull,_⟩ := current.host.addresses
  let t := put (put w 10 table) 14 (address tx.target)
  let z := clear v a
  have step : Link.AtPC text domain s (fuel+5) (start+21) t z := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,live.machine,show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => current.machine.mapped k (by omega) (by omega))
      current.host.pointer ?_
    rw [offset]
    refine Link.Reaches.load mapped current.host.callback ?_
    rw [sp,show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl <| Link.Reaches.store rfl ?_
    dsimp only
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  have keep (k : Nat) (away : k < base v+8 ∨ base v+24 ≤ k) : z k = a k := by
    unfold z clear
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  have held : Preserved w t :=
    (Preserved.put_reg w 10 table rfl).trans (.put_reg _ 14 (address tx.target) rfl)
  exact code.ask image step
    (live.keep (fun i _ q => held i q) (fun k away => keep k (by omega)) access.reader)
    access rfl rfl ((read_same _ _ (fun k lo hi => keep k (by omega))).trans input)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
