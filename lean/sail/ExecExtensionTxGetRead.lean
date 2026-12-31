import ExecExtensionTxGetInvoke
import TxGetIndex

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


abbrev ReadyWords (text : List Nat) (domain : Nat → Prop) (word byte source : Nat)
    (v : Registers) (m : RAM) (values : UInt8 → Option Bytes) :=
  Words text domain word byte source (v 2-112) (v 2) (v 10) (v 11) m values

def suffix (field : Nat) (sel : UInt8) (bs : Bytes) := if indexFlag field = 0 then bs else sel::bs
def operand (values : UInt8 → Option Bytes) (field : Nat) (sel : UInt8) :=
  if indexFlag field = 0 then some 0 else (number values sel).map UInt64.toNat
def result (tx : Link.Transaction) (values : UInt8 → Option Bytes) (field : Nat) (sel : UInt8)
    (work : Work) := (operand values field sel).bind fun i => payload tx field i work

theorem Code.readIndex (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+10) w a)
    (h : Live domain v w pc p len m a (sel::bs)) (rd : w 11 = v 11)
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (indexed : indexFlag (v 13) ≠ 0)
    (access : ∀ index, operand values (v 13) sel = some index →
      Access text domain tx v p len table data index m work) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v pc p len start writer data m work bs (result tx values (v 13) sel work)) s := by
  let t := put (put (put w 12 (rv.plus (w 2) 24)) 10 (rv.plus (w 9) 0)) 1 (address (start+14))
  have entry : Link.AtPC text domain s (fuel+2+2) word t a :=
    (hit.then_tail image (by decide) (code.args rv w)).then_tail image (by decide)
      (Replay.direct_call code.read _)
  have frame : Nested.Frame domain v t 64 pc a := by
    unfold t
    iterate 3 refine Nested.Frame.put ?_ _ _ (by decide)
    exact h.toFrame
  have top : base v+64 = v 2 := h.stack.top
  have := h.stack.room
  have := h.fits
  have := h.above
  have sp : t 2 = base v := frame.sp
  have machine : t 10 = v 10 := (Nat.mod_eq_of_lt (hit.fits 9 (by decide))).trans h.machine
  have out : t 12 = base v+24 := by
    change rv.plus (w 2) 24 = _
    rw [show w 2 = base v from h.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_,u,z,held,status,done,current,written,same,keep⟩ := words.run image entry input h.same
    h.data (pc := start+14) rfl machine rd (by omega) (by omega) (by omega)
      (h.stack.range (by change base v-48 ≤ _; unfold Word.base; omega) (by unfold Word.base; omega))
      (h.stack.range (by change base v-48 ≤ _; omega) (by omega))
  have live : Live domain v u pc p len m z bs :=
    ⟨frame.keep (fun i _ q => held i q)
      (fun i lo hi => keep i (by omega) (by omega) (by omega)),
      current,same,h.above,(held 9 rfl).trans h.machine,
      (held 8 rfl).trans h.destination,(held 18 rfl).trans h.field⟩
  have branch := code.valid u
  rw [status] at branch
  rw [result,operand,if_neg indexed]
  cases eq : number values sel with
  | none =>
    rw [eq,if_pos (by simp)] at branch
    exact .memory (.done (code.failure image (done.then_tail image (by decide) branch)
      live (status.trans (by rw [eq]; rfl))))
  | some x =>
    rw [eq,if_neg (by simp)] at branch
    have valid := access x.toNat (by rw [operand,if_neg indexed,eq]; rfl)
    rw [out] at written
    exact code.query image (done.then_tail image (by decide) branch) live valid (written _ eq)

theorem Code.run (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (flag : v 14 = indexFlag (v 13))
    (stack : Nested.Stack domain v 64 pc) (input : Reader domain v p len)
    (dataIn : OperandReader (v 11) p len m (suffix (v 13) sel bs))
    (words : ReadyWords text domain word byte source v m values)
    (access : ∀ index, operand values (v 13) sel = some index →
      Access text domain tx v p len table data index m work) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v pc p len start writer data m work bs (result tx values (v 13) sel work)) s := by
  obtain ⟨entered,frame⟩ := Nested.enter stack image hit code.push
  let w := put v 2 (base v)
  let t := setup rv w
  let a := storeLE (Nested.saved v 64 m) 8 (base v+24) 0
  have top : base v+64 = v 2 := stack.top
  have := stack.room
  have := hit.fits 2 (by decide)
  have next : Link.AtPC text domain s (fuel+5+5)
      (if indexFlag (v 13) = 0 then start+15 else start+10) t a := by
    apply entered.then_segment image (by decide)
    rw [code.indexed]
    change Link.Reaches domain (.write 8 (rv.plus (base v) 24) 0 _) _ _
    rw [show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    change Link.Reaches _ (if v 14 = 0 then _ else _) _ _
    rw [flag]
    split <;> exact Link.Reaches.tail _ _ _ _
  have locals : Nested.Frame domain v t 64 pc (Nested.saved v 64 m) := by
    unfold t setup
    iterate 3 refine Nested.Frame.put ?_ _ _ (by decide)
    exact frame
  have keep (i : Nat) (away : i < v 2-112 ∨ v 2 ≤ i) : a i = m i := by
    unfold a
    rw [store_outside _ _ _ _ _ (by omega)]
    exact Nested.saved.keep (by decide) (by omega) (by change i < base v+(64-32) ∨ _; omega)
  have live : Live domain v t pc p len m a (suffix (v 13) sel bs) :=
    ⟨locals.keep (.refl _) (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
      input.keep dataIn keep,fun k away _ => keep k away,input.above,
      Nat.mod_eq_of_lt (hit.fits 10 (by decide)),Nat.mod_eq_of_lt (hit.fits 12 (by decide)),
      Nat.mod_eq_of_lt (hit.fits 13 (by decide))⟩
  by_cases direct : indexFlag (v 13) = 0
  · rw [if_pos direct] at next
    rw [suffix,if_pos direct] at live
    rw [result,operand,if_pos direct]
    exact code.query image next live (access 0 (by rw [operand,if_pos direct]))
      (read_store _ _ _ _ (by decide : 0 < 256^8))
  rw [if_neg direct] at next
  rw [suffix,if_neg direct] at live
  exact code.readIndex image next live rfl words input direct access

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
