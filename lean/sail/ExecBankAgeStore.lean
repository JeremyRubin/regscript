import ExecBankAgeCode

/-! The resolved age is live in s1 on both the READ and BWRITE paths. -/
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
  bank : w 11 = id
  index : w 19 = op
  deques : w 8 = pool

theorem Live.ofActive (data : Active domain v w pc m id op pool) :
    Live domain v w pc m id op pool :=
  ⟨data.toFrame, data.machine, data.dst, data.bank, data.index, data.deques⟩

theorem Live.put (data : Live domain v w pc m id op pool) (i x : Nat)
    (ok : (volatile i = true ∨ i = 9) ∧ i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 11) :
    Live domain v (RV64.put w i x) pc m id op pool := by
  have good : volatile i = true ∨ i ∈ slots.map Prod.fst := by
    rcases ok.1 with h|h
    · exact .inl h
    subst i; decide
  refine ⟨data.toFrame.put i x good, (if_neg (Ne.symm ok.2.1)).trans data.machine,
    (if_neg (Ne.symm ok.2.2.1)).trans data.dst, ?_, ?_, ?_⟩
  · exact (if_neg (Ne.symm ok.2.2.2)).trans data.bank
  · exact (if_neg (show 19 ≠ i by rintro rfl; rcases ok.1 with h|h <;> contradiction)).trans data.index
  exact (if_neg (show 8 ≠ i by rintro rfl; rcases ok.1 with h|h <;> contradiction)).trans data.deques

theorem Live.keep (data : Live domain v w pc m id op pool)
    (same : ∀ i, base v+32 ≤ i → i < v 2 → a i = m i) :
    Live domain v w pc a id op pool :=
  ⟨data.toFrame.keep (fun _ _ => rfl) same, data.machine, data.dst, data.bank, data.index, data.deques⟩

def Ready (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start id op pool value : Nat) (m : RAM) :=
  ∃ w n a, (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
    Aged domain v w pc a id op pool value ∧
    Link.AtPC text domain s n (start+(if op = 0 then 248 else 37)) w a

theorem Ready.keep (ready : Ready text domain s v pc start id op pool value a)
    (same : ∀ i, i < base v ∨ v 2 ≤ i → a i = m i) :
    Ready text domain s v pc start id op pool value m := by
  obtain ⟨u, n, z, kept, aged, hit⟩ := ready
  exact ⟨u, n, z, fun i h => (kept i h).trans (same i h), aged, hit⟩

theorem Live.aged (data : Live domain v w pc m id op pool) (eq : w 9 = value) :
    Aged domain v w pc m id op pool value :=
  ⟨data.toFrame, data.machine, data.dst, data.bank, data.index, data.deques, eq⟩

theorem Live.direct (data : Live domain v w pc m id op pool) (eq : w 9 = value)
    (test : AgeBranch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+36) w m) :
    Ready text domain s v pc start id op pool value m := by
  have aged := data.aged eq
  have next := aged.branch test image hit
  rw [show (if op = 0 then start+248 else start+37) =
      start+(if op = 0 then 248 else 37) by split <;> rfl] at next
  exact ⟨w,_,m, fun _ _ => rfl, aged, next⟩

theorem Live.choose {pos : Nat} (data : Live domain v w pc m id op pool) (eq : w 9 = value)
    (test : choose (loadLinked text 0) start pos)
    (read : start+pos+1 = start+248 ∨ ∀ t, runSegment (loadLinked text 0) rv 1 (start+pos+1) t =
      .tail (address (start+248)) t)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+pos) w m) :
    Ready text domain s v pc start id op pool value m := by
  have branch := test w
  rw [data.index] at branch
  by_cases zero : op = 0
  · rw [if_neg (fun ne => ne zero)] at branch
    have next := hit.then_tail image (by decide) branch
    unfold Ready
    rw [if_pos zero]
    rcases read with here | jump
    · rw [here] at next
      exact ⟨w,_,m,fun _ _ => rfl,data.aged eq,next⟩
    exact ⟨w,_,m,fun _ _ => rfl,data.aged eq,next.then_tail image (by decide) (jump w)⟩
  rw [if_pos zero] at branch
  unfold Ready
  rw [if_neg zero]
  exact ⟨w,_,m,fun _ _ => rfl,data.aged eq,hit.then_tail image (by decide) branch⟩

theorem StoreCode.sum {low high : Nat}
    (code : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+245) w m)
    (data : Live domain v w pc m id op pool)
    (left : w 14 = rv.left low 32) (right : w 12 = high)
    (small : low < 2^32) (fits : low+high < 2^64) :
    Ready text domain s v pc start id op pool (low+high) m := by
  have eq : rv.right (rv.left low 32) 32 = low := by
    change ((low <<< 32) % 2^64) >>> 32 = low
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    omega
  have add := code.add rv w
  rw [left, right, eq] at add
  have result := hit.then_tail image (by decide) add
  let t := put (put w 14 low) 9 (rv.plus low high)
  have live : Live domain v t pc m id op pool :=
    (data.put 14 _ (by decide)).put 9 _ (by decide)
  exact live.choose (show t 9 = low+high from Nat.mod_eq_of_lt fits)
    code.select (.inl rfl) image result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
