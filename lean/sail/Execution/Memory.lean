import Execution.Control
import RegScript.RVRam

/-! Compare the sequential Sail runtime's finite byte map to the linked
interpreter's little-endian RAM. Only mapped addresses may be read. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs Sail.ConcurrencyInterfaceV1

noncomputable section

def Covers (s : Cpu) (m : RAM) (domain : Nat → Prop) : Prop :=
  ∀ p, domain p → s.mem[p]? = some (m p).toBitVec

def Mapped (domain : Nat → Prop) (n a : Nat) : Prop :=
  ∀ p, a ≤ p → p < a+n → domain p

variable {s : Cpu} {m : RAM} {domain : Nat → Prop} {n a : Nat}

private theorem byte (h : Covers s m domain) (ha : domain a) :
    (PreSail.readByte a : SailM _) s = .ok (m a).toBitVec s := by
  unfold PreSail.readByte
  have get : s.mem.get? a = some (m a).toBitVec := h a ha
  simp only [Bind.bind, EStateM.bind,
    show (MonadState.get : SailM Cpu) s = .ok s s from rfl, get]
  rfl

theorem Covers.read (h : Covers s m domain) (ok : Mapped domain n a) :
    ∃ w : BitVec (8*n), w.toNat = readLE m n a ∧
      (PreSail.readBytes n a : SailM _) s = .ok (w, none) s := by
  induction n generalizing a with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ n ih =>
    have head := byte h (ok a (by omega) (by omega))
    cases n with
    | zero =>
      refine ⟨(m a).toBitVec, ?_, ?_⟩
      · simp [readLE]
      · rw [PreSail.readBytes]
        simp only [Bind.bind, EStateM.bind, head]
        rfl
    | succ n =>
      obtain ⟨w, val, rest⟩ := ih (a := a+1) fun p lo hi => ok p (by omega) (by omega)
      refine ⟨w +++ (m a).toBitVec, ?_, ?_⟩
      · rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (m a).toBitVec.isLt,
          Nat.shiftLeft_eq, val]
        conv => rhs; rw [readLE]
        change readLE m (n+1) (a+1) * 256 + (m a).toNat = _
        omega
      · rw [PreSail.readBytes]
        simp only [Bind.bind, EStateM.bind, head, rest]
        rfl
        omega

private def deposit (s : Cpu) : Nat → Nat → Nat → Cpu
  | 0, _, _ => s
  | n+1, a, v =>
    deposit {s with mem := s.mem.insert a (BitVec.ofNat 8 v)} n (a+1) (v/256)

private theorem deposit_regs (n a v : Nat) : (deposit s n a v).regs = s.regs := by
  induction n generalizing s a v with
  | zero => rfl
  | succ n ih => rw [deposit, ih]

private theorem lookup (n a v p : Nat) :
    (deposit s n a v).mem[p]? =
      if a ≤ p ∧ p < a+n then some (storeLE m n a v p).toBitVec else s.mem[p]? := by
  induction n generalizing s a v with
  | zero => rw [deposit, if_neg (by omega)]
  | succ n ih =>
    rw [deposit, ih, storeLE]
    dsimp only
    by_cases eq : p = a
    · subst p
      rw [if_neg (by omega)]
      simp
      rfl
    rw [if_neg eq]
    by_cases hit : a ≤ p ∧ p < a+(n+1)
    · rw [if_pos hit, if_pos (by omega)]
    rw [if_neg hit, if_neg (by omega)]
    simp [Std.ExtHashMap.getElem?_insert, Ne.symm eq]

private theorem shr_fits (w : BitVec (8*(n+1))) : w.toNat / 2^8 < 2^(8*n) := by
  apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
  rw [← Nat.pow_add]
  exact w.isLt

private theorem bytes_tail (a : Nat) (w : BitVec (8*(n+1))) :
    (List.ofFn fun i : Fin (n+1) => (a + i.val, w.extractLsb' (8 * i.val) 8)) =
      (a, BitVec.ofNat 8 w.toNat) :: List.ofFn fun i : Fin n =>
        (a + 1 + i.val, (w.extractLsb' 8 (8*n)).extractLsb' (8 * i.val) 8) := by
  rw [List.ofFn_succ]
  congr 1
  · congr 1
    funext i
    apply Prod.ext
    · simp; omega
    · simp only [Fin.val_succ, BitVec.extractLsb', BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.mul_succ]
      rw [Nat.mod_eq_of_lt]
      · rw [Nat.div_div_eq_div_mul, Nat.add_comm (8 * i.val), Nat.pow_add]
      · exact shr_fits w

private theorem do_write (w : BitVec (8*n)) :
    (PreSail.writeBytes a w : SailM Bool) s = .ok true (deposit s n a w.toNat) := by
  induction n generalizing s a with
  | zero => rfl
  | succ n ih =>
    have high : (w.extractLsb' 8 (8*n)).toNat = w.toNat / 256 := by
      rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt]
      exact shr_fits w
    rw [PreSail.writeBytes, bytes_tail, deposit, ← high]
    exact ih (s := {s with mem := s.mem.insert a (BitVec.ofNat 8 w.toNat)}) (a := a+1)
      (w.extractLsb' 8 (8*n))

theorem Covers.write (h : Covers s m domain) (a : Nat) (w : BitVec (8*n)) :
    ∃ t, (PreSail.writeBytes a w : SailM Bool) s = .ok true t ∧ t.regs = s.regs ∧
      Covers t (storeLE m n a w.toNat) domain := by
  refine ⟨_, do_write w, deposit_regs _ _ _, ?_⟩
  intro p hp
  rw [lookup (m := m)]
  split
  · rfl
  · rw [store_outside _ _ _ _ _ (by omega)]
    exact h p hp

end

run_cmd auditExecution

end RegScript.RV64.SailProof
