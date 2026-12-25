import ExecBankAgeCode

/-! All decoded ages go to the same eight-byte slot before entering READ or BWRITE. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool value : Nat}
  {tag upper : UInt8} {bs rest : Bytes}

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (id op pool : Nat) : Prop extends Frame domain v w pc m where
  machine : w 10 = v 10
  dst : w 13 = v 13
  bank : w 9 = id
  index : w 19 = op
  deques : w 8 = pool

theorem Live.ofActive (data : Active domain v w pc m id op pool) :
    Live domain v w pc m id op pool :=
  ⟨data.toFrame, data.machine, data.dst, data.bank, data.index, data.deques⟩

theorem Live.put (data : Live domain v w pc m id op pool) (i x : Nat)
    (ok : volatile i = true ∧ i ≠ 10 ∧ i ≠ 13) :
    Live domain v (RV64.put w i x) pc m id op pool := by
  have := ok.1
  refine ⟨data.toFrame.put i x (.inl ok.1), (if_neg (Ne.symm ok.2.1)).trans data.machine,
    (if_neg (Ne.symm ok.2.2)).trans data.dst, ?_, ?_, ?_⟩
  · exact (if_neg (show 9 ≠ i by rintro rfl; contradiction)).trans data.bank
  · exact (if_neg (show 19 ≠ i by rintro rfl; contradiction)).trans data.index
  exact (if_neg (show 8 ≠ i by rintro rfl; contradiction)).trans data.deques

theorem Live.keep (data : Live domain v w pc m id op pool)
    (same : ∀ i, base v+40 ≤ i → i < v 2 → a i = m i) :
    Live domain v w pc a id op pool :=
  ⟨data.toFrame.keep (fun _ _ => rfl) same, data.machine, data.dst, data.bank, data.index, data.deques⟩

def Ready (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start id op pool value : Nat) (m : RAM) :=
  ∃ w n a, (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
    Aged domain v w pc a id op pool value ∧
    Link.AtPC text domain s n (start+(if op = 0 then 36 else 329)) w a

theorem Ready.keep (ready : Ready text domain s v pc start id op pool value a)
    (same : ∀ i, i < base v ∨ v 2 ≤ i → a i = m i) :
    Ready text domain s v pc start id op pool value m := by
  obtain ⟨u, n, z, kept, aged, hit⟩ := ready
  exact ⟨u, n, z, fun i h => (kept i h).trans (same i h), aged, hit⟩

theorem store {pos reg : Nat}
    (code : write (loadLinked text 0) pos reg)
    (test : choose (loadLinked text 0) start (pos+1))
    (read : pos+2 = start+36 ∨ ∀ t, runSegment (loadLinked text 0) rv 1 (pos+2) t =
      .tail (address (start+36)) t)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel pos w m)
    (data : Live domain v w pc m id op pool)
    (eq : w reg = value) (fits : value < 2^64) :
    Ready text domain s v pc start id op pool value m := by
  have := data.stack.top
  have := data.stack.fits 2
  let a := storeLE m 8 (base v+8) value
  have step : Link.AtPC text domain s (fuel+1) (pos+1) w a := by
    apply hit.then_segment image (by decide)
    rw [code, data.sp, eq, show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have saved : Aged domain v w pc a id op pool value :=
    ⟨data.toFrame.keep (fun _ _ => rfl) (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
      data.machine, data.dst, data.bank, data.index, data.deques, read_store _ _ _ _ fits⟩
  have same : ∀ i, i < base v ∨ v 2 ≤ i → a i = m i := fun i h =>
    store_outside _ _ _ _ _ (by omega)
  have branch := test w
  rw [data.index] at branch
  unfold Ready
  by_cases zero : op = 0
  · rw [if_neg (fun ne => ne zero)] at branch
    have next : Link.AtPC text domain s (fuel+2) (pos+2) w a := step.then_tail image (by decide) branch
    rw [if_pos zero]
    rcases read with here | jump
    · rw [here] at next
      exact ⟨w, _, a, same, saved, next⟩
    exact ⟨w, _, a, same, saved, next.then_tail image (by decide) (jump w)⟩
  rw [if_pos zero] at branch
  rw [if_neg zero]
  exact ⟨w, _, a, same, saved, step.then_tail image (by decide) branch⟩

theorem StoreCode.finish
    (code : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+195) w m)
    (data : Live domain v w pc m id op pool)
    (eq : w 11 = value) (fits : value < 2^64) :
    Ready text domain s v pc start id op pool value m :=
  store code.extended code.select (.inr code.read) image hit data eq fits

theorem StoreCode.sum {low high : Nat}
    (code : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+193) w m)
    (data : Live domain v w pc m id op pool)
    (left : w 12 = rv.left low 32) (right : w 11 = high)
    (small : low < 2^32) (fits : low+high < 2^64) :
    Ready text domain s v pc start id op pool (low+high) m := by
  have eq : rv.right (rv.left low 32) 32 = low := by
    change ((low <<< 32) % 2^64) >>> 32 = low
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    omega
  have add := code.add rv w
  rw [left, right, eq] at add
  exact code.finish image (hit.then_tail image (by decide) add)
    ((data.put 12 _ (by decide)).put 11 _ (by decide)) (Nat.mod_eq_of_lt fits) fits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
