import SailBridge
import Execution.Audit

/-! Integer registers in the pinned Sail sequential state. The table only
names the writable slots. Sail itself supplies the semantics of x0. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

noncomputable section

abbrev Cpu := SequentialState RegisterType trivialChoiceSource

abbrev Index := BitVec 5

private def slot (i : Fin 31) : { k : Register // RegisterType k = Word } :=
  (#[
    ⟨.x1, rfl⟩, ⟨.x2, rfl⟩, ⟨.x3, rfl⟩, ⟨.x4, rfl⟩, ⟨.x5, rfl⟩,
    ⟨.x6, rfl⟩, ⟨.x7, rfl⟩, ⟨.x8, rfl⟩, ⟨.x9, rfl⟩, ⟨.x10, rfl⟩,
    ⟨.x11, rfl⟩, ⟨.x12, rfl⟩, ⟨.x13, rfl⟩, ⟨.x14, rfl⟩, ⟨.x15, rfl⟩,
    ⟨.x16, rfl⟩, ⟨.x17, rfl⟩, ⟨.x18, rfl⟩, ⟨.x19, rfl⟩, ⟨.x20, rfl⟩,
    ⟨.x21, rfl⟩, ⟨.x22, rfl⟩, ⟨.x23, rfl⟩, ⟨.x24, rfl⟩, ⟨.x25, rfl⟩,
    ⟨.x26, rfl⟩, ⟨.x27, rfl⟩, ⟨.x28, rfl⟩, ⟨.x29, rfl⟩, ⟨.x30, rfl⟩,
    ⟨.x31, rfl⟩] : Array { k : Register // RegisterType k = Word })[i.val]'i.isLt

def Outside (k : Register) := ∀ i, (slot i).val ≠ k

private theorem distinct : ∀ i j, (slot i).val = (slot j).val → i = j := by
  decide +kernel

def setReg (s : Cpu) (k : Register) (v : RegisterType k) : Cpu :=
  { s with regs := s.regs.insert k v }

theorem read_of_get {s : Cpu} {k : Register} {v : RegisterType k}
    (h : s.regs.get? k = some v) : readReg k s = .ok v s := by
  unfold readReg PreSail.readReg
  simp only [Bind.bind, EStateM.bind,
    show (MonadState.get : SailM Cpu) s = .ok s s from rfl, h]
  rfl

private theorem read_slot (i : Fin 31) :
    rX_bits (.Regidx (.ofFin i.succ)) =
      (readReg (slot i).val >>= fun w => pure (cast (slot i).property w)) := by
  repeat (cases i using Fin.cases; · rfl
          rename_i i)
  exact Fin.elim0 i

private theorem write_slot (s : Cpu) (v : Word) (i : Fin 31) :
    wX_bits (.Regidx (.ofFin i.succ)) v s =
      .ok () (setReg s (slot i).val (cast (slot i).property.symm v)) := by
  repeat (cases i using Fin.cases; · rfl
          rename_i i)
  exact Fin.elim0 i

/-- Every model register that can be observed agrees exactly with a
word in Sail. In particular this excludes silent truncation at entry. -/
def Gprs (s : Cpu) (r : Registers) : Prop :=
  ∀ i : Fin 31, ∃ w : Word, w.toNat = r (i.val + 1) ∧
    s.regs.get? (slot i).val = some (cast (slot i).property.symm w)

variable {s : Cpu} {r : Registers}

theorem Gprs.read (h : Gprs s r) (a : Index) :
    ∃ w : Word, w.toNat = get r a.toNat ∧ rX_bits (.Regidx a) s = .ok w s := by
  obtain ⟨a⟩ := a
  change Fin 32 at a
  cases a using Fin.cases with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ i =>
    obtain ⟨w, eq, found⟩ := h i
    refine ⟨w, eq, ?_⟩
    rw [read_slot]
    simp only [Bind.bind, EStateM.bind, read_of_get found, cast_cast, cast_eq]
    rfl

theorem Gprs.set (h : Gprs s r) {k : Register} (hk : Outside k) (v : RegisterType k) :
    Gprs (setReg s k v) r := by
  intro i
  obtain ⟨w, eq, found⟩ := h i
  exact ⟨w, eq, by simp [setReg, Std.ExtDHashMap.get?_insert, Ne.symm (hk i), found]⟩

def write (s : Cpu) (d : Index) (v : Word) : Cpu :=
  Fin.cases s (fun i : Fin 31 => setReg s (slot i).val (cast (slot i).property.symm v)) d.toFin

theorem write_eq (d : Index) (v : Word) (s : Cpu) :
    wX_bits (.Regidx d) v s = .ok () (write s d v) := by
  obtain ⟨d⟩ := d
  change Fin 32 at d
  cases d using Fin.cases with
  | zero => rfl
  | succ i => exact write_slot s v i

theorem write_preserves (s : Cpu) (d : Index) (v : Word) {k : Register} (hk : Outside k) :
    (write s d v).regs.get? k = s.regs.get? k := by
  unfold write
  generalize d.toFin = i
  change Fin 32 at i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [setReg, Std.ExtDHashMap.get?_insert, hk i]

theorem write_mem (s : Cpu) (d : Index) (v : Word) : (write s d v).mem = s.mem := by
  unfold write
  generalize d.toFin = i
  change Fin 32 at i
  cases i using Fin.cases <;> rfl

theorem Gprs.write (h : Gprs s r) (d : Index) (v : Word) :
    Gprs (write s d v) (put r d.toNat v.toNat) := by
  obtain ⟨d⟩ := d
  change Fin 32 at d
  intro j
  cases d using Fin.cases with
  | zero => exact h j
  | succ i =>
    change ∃ w : Word, w.toNat = put r (i.val+1) v.toNat (j.val+1) ∧
      (setReg s (slot i).val (cast (slot i).property.symm v)).regs.get? (slot j).val =
        some (cast (slot j).property.symm w)
    by_cases e : i = j
    · subst i
      exact ⟨v, by simp [put], by simp [setReg]⟩
    · have ne : (slot i).val ≠ (slot j).val := mt (distinct i j) e
      obtain ⟨w, eq, found⟩ := h j
      refine ⟨w, ?_, ?_⟩
      · simp [put, Ne.symm (mt Fin.ext e), eq]
      · simp [setReg, Std.ExtDHashMap.get?_insert, ne, found]

/-- Populate all 31 slots, keeping the caller's remaining state intact. -/
private def fill (r : Registers) (s : Cpu) : List (Fin 31) → Cpu
  | [] => s
  | i::is => setReg (fill r s is) (slot i).val
      (cast (slot i).property.symm (BitVec.ofNat 64 (r (i.val+1))))

def install (s : Cpu) (r : Registers) := fill r s (List.finRange 31)

theorem installed (s : Cpu) (fits : ∀ i, 0 < i → i < 32 → r i < 2^64) :
    Gprs (install s r) r := by
  intro i
  refine ⟨BitVec.ofNat 64 (r (i.val+1)), ?_, ?_⟩
  · exact Nat.mod_eq_of_lt (fits _ (by omega) (by omega))
  unfold install
  have mem := List.mem_finRange i
  generalize List.finRange 31 = is at *
  induction is with
  | nil => simp at mem
  | cons j is ih =>
    by_cases e : j = i
    · subst j
      simp [fill, setReg]
    · have ne : (slot j).val ≠ (slot i).val := mt (distinct j i) e
      simpa [fill, setReg, Std.ExtDHashMap.get?_insert, ne] using
        ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

end

run_cmd auditExecution

end RegScript.RV64.SailProof
