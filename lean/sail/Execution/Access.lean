import Execution.Memory
import FlatSlice

/-! Execute the generated LOAD and STORE handlers over flat byte RAM. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat
open Sail.ConcurrencyInterfaceV1

noncomputable section

variable {s t : Cpu} {m : RAM} {domain : Nat → Prop} {r : Registers}
  {pc next : Word} {n : Nat} {a d : Index} {i : BitVec 12}

theorem Covers.same (h : Covers s m domain) (eq : t.mem = s.mem) : Covers t m domain :=
  fun p hp => by rw [eq]; exact h p hp

theorem Staged.same (h : Staged s r pc next) (eq : t.regs = s.regs) :
    Staged t r pc next := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [eq, h.isa]
  · rw [eq, h.mode]
  · rw [eq, h.security]
  · unfold Gprs
    rw [eq]
    exact h.gprs
  · rw [eq, h.here]
  · rw [eq, h.target]

private theorem address_eq (x : Word) (imm : BitVec 12) :
    (x + sign_extend (m := 64) imm).toNat = add x.toNat (sx 12 imm.toNat) := by
  change (x + imm.signExtend 64).toNat = _
  rw [BitVec.toNat_add, signExtend (by decide)]
  rfl

private theorem width_ok (h : n ≤ 8) (message : String) :
    LeanRV64D.assert (decide (n ≤ Functions.xlen_bytes)) message s = .ok () s := by
  rw [decide_eq_true (show n ≤ Functions.xlen_bytes from h)]
  rfl

def effective (r : Registers) (a : Index) (i : BitVec 12) :=
  add (get r a.toNat) (sx 12 i.toNat)

def extend (n : Nat) (unsigned : Bool) (v : Nat) :=
  if unsigned then v else sx (8*n) v

theorem load_effect (d : Index) (unsigned : Bool) (width : n ≤ 8)
    (h : Staged s r pc next) (ram : Covers s m domain)
    (access : Mapped domain n (effective r a i)) :
    ∃ t, execute_flat (.LOAD (i, .Regidx a, .Regidx d, unsigned, n)) s =
        .ok RETIRE_SUCCESS t ∧ Covers t m domain ∧
      Staged t (put r d.toNat (extend n unsigned (readLE m n (effective r a i)))) pc next := by
  obtain ⟨x, hx, rx⟩ := h.gprs.read a
  obtain ⟨w, val, read⟩ := ram.read access
  refine ⟨write s d (extend_value unsigned w), ?_, ram.same (write_mem ..), ?_⟩
  · unfold effective at read
    simp only [execute_flat, execute_LOAD, Int.toNat_natCast, Bind.bind, EStateM.bind, width_ok width,
      vmem_read, rx, address_eq, hx, read, Pure.pure, EStateM.pure, write_eq]
  · have post := h.write d (extend_value unsigned w)
    rw [loadValue (by omega), val] at post
    exact post

private theorem slice (x : Word) (n : Nat) (pos : 0 < n) :
    ((Sail.BitVec.extractLsb x ((n : Int) * 8 - 1).toNat 0).setWidth (8*n)).toNat =
      x.toNat % 2^(8*n) := by
  simp only [BitVec.toNat_setWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    show ((n : Int) * 8 - 1).toNat - 0 + 1 = 8*n by omega, Nat.mod_mod]

theorem store_effect (d : Index) (pos : 0 < n) (width : n ≤ 8)
    (h : Staged s r pc next) (ram : Covers s m domain) (a : Index) (i : BitVec 12) :
    ∃ t, execute_flat (.STORE (i, .Regidx d, .Regidx a, n)) s = .ok RETIRE_SUCCESS t ∧
      Covers t (storeLE m n (effective r a i) (get r d.toNat % 2^(8*n))) domain ∧
      Staged t r pc next := by
  obtain ⟨x, hx, rx⟩ := h.gprs.read a
  obtain ⟨v, hv, rv'⟩ := h.gprs.read d
  let data := (Sail.BitVec.extractLsb v ((n : Int) * 8 - 1).toNat 0).setWidth (8*n)
  obtain ⟨t, stored, regs, cover⟩ := ram.write (effective r a i) data
  refine ⟨t, ?_, ?_, h.same regs⟩
  · unfold effective data at stored
    simp only [execute_flat, execute_STORE, Int.toNat_natCast, Bind.bind, EStateM.bind, width_ok width,
      rv', Pure.pure, EStateM.pure, vmem_write, rx, address_eq, hx, stored]
  · unfold data at cover
    rw [slice _ _ pos, hv] at cover
    exact cover

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
