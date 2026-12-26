import Link.Spills
import Link.Epilogue
import VerifierOperandReader
import RegScript.CSourceScanBase

/-! The linked scan_base entry, stack footprint and return. Byte temporaries
  use the low half of the frame and the two spills occupy the high half. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Site where
  start : Nat
  byte : Nat
  take : Nat

def slots : List (Nat × Nat) := [(1,24), (8,16)]

def base (v : Registers) := v 2-32

def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Resources (domain : Nat → Prop) (v : Registers) (p len pc : Nat) : Prop where
  room : 32 ≤ v 2
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  stack : Mapped domain 32 (base v)
  header : Mapped domain 24 (v 10)
  program : Mapped domain len p
  reader : v 10+24 ≤ base v ∨ v 2 ≤ v 10
  bytes : p+len ≤ base v ∨ v 2 ≤ p

/-- Both operand scanners save s0. The base scanner immediately
  puts the reader there. Policy saves the reader only on two arms. -/
structure Live (v w : Registers) (s0 : Nat := v 10) : Prop where
  sp : w 2 = base v
  rd : w 8 = s0
  quiet : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i

def Kept (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 10+16 ∨ v 10+24 ≤ i) → a i = m i

structure Active (v : Registers) (m : RAM) (w : Registers) (a : RAM) (s0 : Nat := v 10) : Prop
    extends Live v w s0 where
  kept : Kept v a m
  intact : ∀ i, base v+16 ≤ i → i < v 2 → a i = saved v m i

def Result (v : Registers) (p len : Nat) (a : RAM) (status : Nat) : Option (List UInt8) → Prop
  | none => status = 0
  | some rest => status = 1 ∧ OperandReader (v 10) p len a rest

def Done (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (l : Site) (v : Registers) (m : RAM) (p len : Nat) (rest : Option (List UInt8)) :=
  ∃ cost w a, Active v m w a ∧ Result v p len a (w 10) rest ∧
    Link.AtPC text domain s cost (l.start+49) w a

variable {domain : Nat → Prop} {v w t : Registers} {pc p len fuel : Nat}
  {s : Cpu} {m a : RAM} {text : List Nat} {l : Site} {bs : List UInt8}

theorem Resources.top (h : Resources domain v p len pc) : base v + 32 = v 2 :=
  Nat.sub_add_cancel h.room

theorem slots_bound : ∀ x ∈ slots, 16 ≤ x.2 ∧ x.2+8 ≤ 32 := by decide +kernel

theorem Resources.unchanged (h : Resources domain v p len pc) (i : Nat)
    (away : i < base v ∨ v 2 ≤ i) : saved v m i = m i := by
  apply Spill.untouched_byte
  intro x mem
  have := slots_bound x mem
  have := h.top
  omega

theorem Resources.input (h : Resources domain v p len pc) (data : OperandReader (v 10) p len m bs) :
    OperandReader (v 10) p len (saved v m) bs := by
  have := h.reader
  have := h.bytes
  exact data.keep fun i region => h.unchanged i (by omega)

variable {s0 : Nat}

theorem Live.write (h : Live v w s0) (i x : Nat) (ok : volatile i = true ∨ i = 1) :
    Live v (put w i x) s0 := by
  have other : i ≠ 2 ∧ i ≠ 8 := by simp [volatile] at ok; omega
  refine ⟨by rw [put, if_neg (Ne.symm other.1), h.sp], by rw [put, if_neg (Ne.symm other.2), h.rd], ?_⟩
  intro j quiet sp free
  have := h.quiet j quiet sp free
  have ne : j ≠ 1 := by simp [slots] at free; omega
  rw [put, if_neg (by rintro rfl; simp [quiet, ne] at ok), this]

theorem Active.write (h : Active v m w a s0) (i x : Nat)
    (ok : volatile i = true ∨ i = 1) :
    Active v m (put w i x) a s0 := ⟨h.toLive.write i x ok, h.kept, h.intact⟩

theorem Active.resume (h : Active v m w a s0) (abi : Preserved w t) :
    Active v m t a s0 :=
  ⟨⟨(abi 2 rfl).trans h.sp, (abi 8 rfl).trans h.rd,
    fun i q sp free => (abi i q).trans (h.quiet i q sp free)⟩, h.kept, h.intact⟩

theorem Active.finish {ret : Nat} (h : Active v m w a s0) (image : Link.Image text)
    (pop : Link.Epilogue (loadLinked text 0) ret 32 slots)
    (r : Resources domain v p len pc)
    (hit : Link.AtPC text domain s fuel ret w a) :
    ∃ u, Preserved v u ∧ u 10 = w 10 ∧ Link.AtPC text domain s (fuel+4) pc u a := by
  have := r.top
  refine pop.run image hit (by rw [h.sp, r.top]) (r.fits 2) r.link (by decide)
    (by decide) (by decide) h.quiet ?_
  intro x mem
  rw [h.sp]
  have bound := slots_bound x mem
  refine ⟨bound.2, fun i lo hi => r.stack i (by omega) (by omega), ?_⟩
  have store := Link.saved_words (m := m) (base := base v) (size := 32) r.fits
    (fun z member => (slots_bound z member).2) (by decide +kernel) x mem
  exact (read_same _ _ fun i lo hi => h.intact i (by omega) (by omega)).trans store

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
