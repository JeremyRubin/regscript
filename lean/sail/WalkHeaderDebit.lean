import WalkHeaderDebitCode

/-! Compare the header cost and either reject without stores or
  debit both words and install the number of routines. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n : Nat}
  {hdr : Compute.Header} {xs : ReleaseDirectory.Wire} {program : List UInt8}
  {work next : Work}

structure HeaderMeter (domain : Nat → Prop) (v : Registers) (m : RAM) (work : Work) : Prop where
  spent : Cell domain v m 4 (v 10+16) work.spent.toNat
  remaining : Cell domain v m 4 (v 10+20) work.remaining.toNat

def headerCost (hdr : Compute.Header) := hdr.banks + hdr.routines

def paidRAM (v : Registers) (m : RAM) (next : Work) (hdr : Compute.Header) :=
  storeLE (receipt v m next) 4 (v 2+9728) hdr.routines

private theorem billRegs (op : Alu) (w : Registers) (value : Nat) :
    let t := billing op w value
    Restores w t ∧ t 10 = w 10 ∧ t 12 = op.signed 32 value ∧ t 11 = op.plus (w 10) (w 18) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [billing, put, free, ↓reduceIte]

private theorem paymentRegs (op : Alu) (w : Registers) (value : Nat) :
    let t := paidRegs op w value
    Restores w t ∧ t 10 = w 10 ∧ t 11 = op.plus (op.signed 32 value) (w 11) ∧
      t 12 = op.subWord (w 12) (w 11) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
  simp only [paidRegs, put, free, ↓reduceIte]

theorem HeaderDebit.price (code : HeaderDebit (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (hit : Link.AtPC text domain s fuel (site-296) w m)
    (meter : HeaderMeter domain v m work) (banks : w 10 = hdr.banks)
    (routines : w 18 = hdr.routines) (small : headerCost hdr ≤ 319) :
    ∃ t, Link.AtPC text domain s (fuel+3)
        (if work.remaining.toNat < headerCost hdr then site+135 else site-293) t m ∧
      Restores w t ∧ t 10 = hdr.banks ∧ t 12 = rv.signed 32 work.remaining.toNat ∧
      t 11 = headerCost hdr := by
  obtain ⟨same, count, balance, cost⟩ := billRegs rv w work.remaining.toNat
  have fits := meter.remaining.fits
  have sum : rv.plus (w 10) (w 18) = headerCost hdr := by
    rw [banks, routines]; exact Nat.mod_eq_of_lt (show headerCost hdr < 2^64 by omega)
  rw [sum] at cost
  refine ⟨_, ?_, same, count.trans banks, balance, cost⟩
  apply hit.then_segment image (by decide)
  rw [code.check, args.machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load meter.remaining.mapped meter.remaining.read ?_
  simp only [balance, cost, billing.short _ small]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem HeaderDebit.pay (code : HeaderDebit (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-293) w m)
    (meter : HeaderMeter domain v m work) (banks : w 10 = hdr.banks)
    (routines : w 18 = hdr.routines) (small : headerCost hdr ≤ 319)
    (balance : w 12 = rv.signed 32 work.remaining.toNat) (cost : w 11 = headerCost hdr)
    (enough : headerCost hdr ≤ work.remaining.toNat) :
    ∃ t, Link.AtPC text domain s (fuel+7)
        (if hdr.banks = 0 then site-164 else site-286) t
        (paidRAM v m (bodyCost work (headerCost hdr)) hdr) ∧
      Restores w t ∧ t 10 = hdr.banks := by
  obtain ⟨same, count, spent, left⟩ := paymentRegs rv w work.spent.toNat
  have fits := meter.remaining.fits
  have room := bounds.room
  have low : rv.low hdr.routines = hdr.routines := by
    unfold headerCost at small
    exact Nat.mod_eq_of_lt (show hdr.routines < 2^32 by omega)
  refine ⟨_, ?_, same, count.trans banks⟩
  apply hit.then_segment image (by decide)
  rw [code.update, args.machine, args.baseAddress,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 0 = v 2+9728 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load meter.spent.mapped meter.spent.read ?_
  dsimp only
  rw [spent, left, balance, cost, routines, banks]
  refine Link.Reaches.store (paidRegs.spent work.spent small)
    (Link.Reaches.store (paidRegs.balance work.remaining enough) (Link.Reaches.store low ?_))
  split <;> exact Link.Reaches.tail _ _ _ _

theorem HeaderDebit.run (code : HeaderDebit (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-296) w m)
    (meter : HeaderMeter domain v m work) (banks : w 10 = hdr.banks)
    (routines : w 18 = hdr.routines) (small : headerCost hdr ≤ 319) :
    ∃ steps t, Restores w t ∧
      ((debit (headerCost hdr) work = some (false,work) ∧
        Link.AtPC text domain s steps (site+135) t m) ∨
      ∃ next, debit (headerCost hdr) work = some (true,next) ∧ t 10 = hdr.banks ∧
        Link.AtPC text domain s steps (if hdr.banks = 0 then site-164 else site-286) t
          (paidRAM v m next hdr)) := by
  obtain ⟨_, step, same, count, balance, cost⟩ := code.price image args hit meter banks routines small
  rw [debit_eq]
  split at step
  · rename_i short
    exact ⟨_, _, same, .inl ⟨if_pos short, step⟩⟩
  rename_i enough
  obtain ⟨_, done, saved, value⟩ := code.pay image (args.restored same step) bounds step meter
    count ((same 18 (by decide) rfl).trans routines) small balance cost (Nat.le_of_not_gt enough)
  exact ⟨_, _, composeSaved same saved, .inr ⟨_, if_neg enough, value, done⟩⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
