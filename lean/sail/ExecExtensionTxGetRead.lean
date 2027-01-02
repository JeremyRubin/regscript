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
  {post : Cpu → Prop}

open WalkBatch

variable {writer : Nat} {values : UInt8 → Option Bytes}


abbrev ReadyWords (text : List Nat) (domain : Nat → Prop) (word byte source : Nat)
    (v : Registers) (m : RAM) (values : UInt8 → Option Bytes) :=
  Words text domain word byte source (v 2-48) (v 2+1256) (v 8) (v 18) m values

def suffix (field : Nat) (sel : UInt8) (bs : Bytes) := if indexFlag field = 0 then bs else sel::bs
def operand (values : UInt8 → Option Bytes) (field : Nat) (sel : UInt8) :=
  if indexFlag field = 0 then some 0 else (number values sel).map UInt64.toNat
def result (tx : Link.Transaction) (values : UInt8 → Option Bytes) (field : Nat) (sel : UInt8) := (operand values field sel).bind fun i => payload tx field i

theorem Code.readIndex (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+84) w a)
    (h : Live domain v w p len m a (sel::bs))
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (indexed : indexFlag (v 20) ≠ 0)
    (access : ∀ index, operand values (v 20) sel = some index →
      Access text domain tx v p len table data index m) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v p len start writer data m bs (result tx values (v 20) sel)) s := by
  let t := put (put (put (put w 12 (rv.plus (w 2) 192)) 10 (rv.plus (w 8) 0))
    11 (rv.plus (w 18) 0)) 1 (address (start+89))
  have entry : Link.AtPC text domain s (fuel+3+2) word t a :=
    (hit.then_tail image (by decide) (code.args rv w)).then_tail image (by decide)
      (Replay.direct_call code.read _)
  have frame : Restores v t := by
    intro i ne quiet
    have : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
    unfold t put
    simp only [if_neg ne, if_neg this.1, if_neg this.2.1, if_neg this.2.2]
    exact h.held i ne quiet
  have := h.stack.room
  have := h.fits
  have := h.above
  have sp : t 2 = v 2 := h.sp
  have machine : t 10 = v 8 := (Nat.mod_eq_of_lt (hit.fits 8 (by decide))).trans h.machine
  have rd : t 11 = v 18 :=
    (Nat.mod_eq_of_lt (hit.fits 18 (by decide))).trans (h.held 18 (by decide) rfl)
  have out : t 12 = v 2+192 := by
    change rv.plus (w 2) 192 = _
    rw [h.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_,u,z,held,status,done,current,written,same,_⟩ := words.run image entry input h.same
    h.data (pc := start+89) rfl machine rd (by omega) (by omega) (by omega)
      (h.stack.range (by unfold Word.base; omega) (by unfold Word.base; omega))
      (h.stack.range (by omega) (by omega))
  have live : Live domain v u p len m z bs :=
    ⟨h.stack, fun i ne q => (held i q).trans (frame i ne q), current, same, h.above⟩
  have branch := code.valid u
  rw [status] at branch
  rw [result,operand,if_neg indexed]
  cases eq : number values sel with
  | none =>
    rw [eq,if_pos (by simp)] at branch
    exact .memory (.done (live.failure (done.then_tail image (by decide) branch) (status.trans (by rw [eq]; rfl))))
  | some x =>
    rw [eq,if_neg (by simp)] at branch
    have valid := access x.toNat (by rw [operand,if_neg indexed,eq]; rfl)
    rw [out] at written
    exact code.query image (done.then_tail image (by decide) branch) live valid (written _ eq)

theorem Code.run (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+81) v m)
    (flag : rv.ltU (v 10) 7 = indexFlag (v 20))
    (stack : Scratch domain v) (input : Reader domain v p len)
    (dataIn : OperandReader (v 18) p len m (suffix (v 20) sel bs))
    (words : ReadyWords text domain word byte source v m values)
    (access : ∀ index, operand values (v 20) sel = some index →
      Access text domain tx v p len table data index m) :
    Link.ThroughTransaction text domain tx
      (Prepared text domain v p len start writer data m bs (result tx values (v 20) sel)) s := by
  let t := put v 11 (rv.plus 0 6)
  let a := storeLE m 8 (v 2+192) 0
  have := input.above
  have := dataIn.room
  have branch : 6 < v 10 ↔ indexFlag (v 20) = 0 := by
    rw [← flag]
    change 6 < v 10 ↔ (if v 10 < 7 then 1 else 0) = 0
    split <;> omega
  have next : Link.AtPC text domain s (fuel+3)
      (if indexFlag (v 20) = 0 then start+90 else start+84) t a := by
    apply hit.then_segment image (by decide)
    rw [code.indexed,show rv.plus (v 2) 192 = v 2+192 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    change Link.Reaches _ (if 6 < v 10 then _ else _) _ _
    by_cases direct : indexFlag (v 20) = 0
    · rw [if_pos (branch.mpr direct), if_pos direct]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (fun lt => direct (branch.mp lt)), if_neg direct]
    exact Link.Reaches.tail _ _ _ _
  have keep (i : Nat) (away : i < v 2-48 ∨ v 2+1256 ≤ i) : a i = m i :=
    store_outside _ _ _ _ _ (by omega)
  have live : Live domain v t p len m a (suffix (v 20) sel bs) :=
    ⟨stack, fun i _ quiet => Preserved.put_reg v 11 (rv.plus 0 6) rfl i quiet,
      input.keep dataIn keep,fun k away _ => keep k away,input.above⟩
  by_cases direct : indexFlag (v 20) = 0
  · rw [if_pos direct] at next
    rw [suffix,if_pos direct] at live
    rw [result,operand,if_pos direct]
    exact code.query image next live (access 0 (by rw [operand,if_pos direct]))
      (read_store _ _ _ _ (by decide : 0 < 256^8))
  rw [if_neg direct] at next
  rw [suffix,if_neg direct] at live
  exact code.readIndex image next live words input direct access

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
