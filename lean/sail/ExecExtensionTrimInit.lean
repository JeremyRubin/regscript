import ExecExtensionTrimOperands

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 768
set_option maxHeartbeats 180000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


variable {region last : UInt8}

def suffix (region sel last : UInt8) (bs : Bytes) :=
  if region &&& 128 ≠ 0 then bs else sel::last::bs

def answer (values : UInt8 → Option Bytes) (region sel last : UInt8) (first cap count : Nat) :=
  if region &&& 128 ≠ 0 then checked first cap count count 0 else operands values sel last first cap count

theorem answer.all (all : region &&& 128 ≠ 0) :
    answer values region sel last first cap count = some (0,0) := by
  simp [answer,all,checked,keptStart]

def locals (v : Registers) (count : Nat) (m : RAM) :=
  storeLE (storeLE m 8 (Nested.base v 48+8) count) 8 (Nested.base v 48) 0

def initialized (op : Alu) (w : Registers) (count : Nat) :=
  put (put (put (row op w) 13 count) 15 (op.plus 0 127)) 14 (op.plus count 0)

theorem initialized.fields (op : Alu) (w : Registers) (count : Nat) :
    let t := initialized op w count
    t 10 = w 10 ∧ t 11 = w 11 ∧ t 13 = count ∧ t 14 = op.plus count 0 ∧ t 18 = row op w 18 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Code.initRow (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+11) w a)
    (h : State domain v w pc p len m a (suffix region sel last bs))
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (target : row rv w 18 = rowPtr) (reg : w 12 = region.toNat)
    (machine : w 10 = v 10) (reader : w 11 = v 11) :
    Result text domain s v pc p len rowPtr m bs (answer values region sel last first cap count) := by
  have := h.stack.top
  have := h.stack.room
  have := h.fits
  have := bank.room
  have := bank.live
  have := bank.limit
  have small : count < 2^64 := by omega
  let t := initialized rv w count
  let z := locals v count a
  have started : Link.AtPC text domain s (fuel+10)
      (if region &&& 128 ≠ 0 then start+36 else start+21) t z := by
    apply hit.then_segment image (by decide)
    rw [code.init]
    dsimp only
    rw [target, show rv.plus rowPtr 12 = rowPtr+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => bank.mapped k (by omega) (by omega))
      (bank.keep h.same).length ?_
    rw [h.sp, show rv.plus (Nested.base v 48) 8 = Nested.base v 48+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (Nested.base v 48) 0 = Nested.base v 48 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl <| Link.Reaches.store rfl ?_
    rw [reg]
    change Link.Reaches _ (if 127 < region.toNat then _ else _) _ _
    simp only [(regionBits region).2.2.2]
    split <;> exact Link.Reaches.tail _ _ _ _
  have same (i : Nat) (away : i < Nested.base v 48 ∨ Nested.base v 48+16 ≤ i) : z i = a i := by
    unfold z locals
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  have frame : Nested.Frame domain v t 48 pc a := by
    unfold t initialized row
    iterate 7 refine Nested.Frame.put ?_ _ _ (by decide)
    exact h.toFrame
  have live : State domain v t pc p len m z (suffix region sel last bs) :=
    ⟨frame.keep (.refl _) (fun i lo hi => same i (by omega)),
      input.keep h.data (fun i away => same i (by omega)),
      fun i away cur => (same i (by omega)).trans (h.same i away cur),h.header⟩
  obtain ⟨mac,rd,f,n,slot⟩ := initialized.fields rv w count
  unfold answer
  by_cases all : region &&& 128 ≠ 0
  · rw [if_pos all] at started ⊢
    rw [suffix,if_pos all] at live
    exact code.backCheck image started live bank apart (slot.trans target) (n.trans (Nat.mod_eq_of_lt small)) f
      (read_store _ _ _ _ (by decide : 0 < 256^8)) (Nat.le_refl _)
  rw [if_neg all] at started ⊢
  rw [suffix,if_neg all] at live
  exact code.both image started live bank apart words input (slot.trans target) (mac.trans machine) (rd.trans reader)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
