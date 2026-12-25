import Execution.Access
import Execution.Run

/-! Simulation invariant for a linked instruction. A jump can leave the
text only through an aligned external transfer. The continuation may
contain further memory operations, calls and returns. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

/-- Every load on the actual execution path has a backing byte in Sail.
The write case continues with the changed RAM. -/
def Backed (domain : Nat → Prop) : Trace → RAM → Prop
  | .read n a k, m => Mapped domain n a ∧ Backed domain (k (readLE m n a)) m
  | .write n a v t, m => Backed domain t (storeLE m n a v)
  | _, _ => True

structure Exit where
  target : Nat
  regs : Registers
  ram : RAM

structure Reaches (domain : Nat → Prop) (t : Trace) (m : RAM) (exit : Exit) : Prop where
  backed : Backed domain t m
  result : t.drive m = (.tail exit.target exit.regs, exit.ram)

abbrev Next := Nat → Registers → Trace

def After (pc : Nat) (domain : Nat → Prop) (k : Next) (exit : Exit) (t : Cpu) : Prop :=
  (Staged t exit.regs (ptr pc) (BitVec.ofNat 64 exit.target) ∧ Covers t exit.ram domain) ∨
  ∃ q r m, Staged t r (ptr pc) (ptr q) ∧ Covers t m domain ∧ Reaches domain (k q r) m exit

structure Sound (pc : Nat) (i : Insn) (op : instruction) : Prop where
  step : ∀ {words s r m domain k exit},
    address (pc+1) < 2^64 → Staged s r (ptr pc) (ptr (pc+1)) → Covers s m domain →
    Reaches domain (linkedStep rv words i pc r k) m exit →
    ∃ t, execute_flat op s = .ok RETIRE_SUCCESS t ∧ After pc domain k exit t

variable {pc : Nat} {op : instruction} {i : Insn} {a b d : Index}

theorem assignment {f : Nat → Registers → Nat}
    (exec : ∀ {s r}, address (pc+1) < 2^64 → Staged s r (ptr pc) (ptr (pc+1)) →
      ∃ v : Word, v.toNat = f pc r ∧
        execute_flat op s = .ok RETIRE_SUCCESS (write s d v))
    (model : ∀ words r k, linkedStep rv words i pc r k =
      k (pc+1) (put r d.toNat (f pc r))) : Sound pc i op where
  step {words s r m domain k exit} fits h ram path := by
    obtain ⟨v, val, run⟩ := exec fits h
    rw [model] at path
    have post := h.write d v
    rw [val] at post
    exact ⟨_, run, Or.inr ⟨_, _, _, post, ram.same (write_mem ..), path⟩⟩

theorem binary_rule {f : Nat → Nat → Nat}
    (exec : execute_flat op = binary (.Regidx a) (.Regidx b) (.Regidx d) f)
    (fits : ∀ x y : Word, f x.toNat y.toNat < 2^64)
    (model : ∀ words r k, linkedStep rv words i pc r k =
      k (pc+1) (put r d.toNat (f (get r a.toNat) (get r b.toNat)))) :
    Sound pc i op := by
  refine assignment (f := fun _ r => f (get r a.toNat) (get r b.toNat)) ?_ model
  intro s r _ h
  obtain ⟨x, hx, rx⟩ := h.gprs.read a
  obtain ⟨y, hy, ry⟩ := h.gprs.read b
  refine ⟨BitVec.ofNat 64 (f x.toNat y.toNat), ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits x y), hx, hy]
  · simp only [exec, binary, Bind.bind, EStateM.bind, rx, ry, write_eq]
    rfl

theorem unary_rule {f : Nat → Nat}
    (exec : execute_flat op = unary (.Regidx a) (.Regidx d) f)
    (fits : ∀ x : Word, f x.toNat < 2^64)
    (model : ∀ words r k, linkedStep rv words i pc r k =
      k (pc+1) (put r d.toNat (f (get r a.toNat)))) : Sound pc i op := by
  refine assignment (f := fun _ r => f (get r a.toNat)) ?_ model
  intro s r _ h
  obtain ⟨x, hx, rx⟩ := h.gprs.read a
  refine ⟨BitVec.ofNat 64 (f x.toNat), ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits x), hx]
  · simp only [exec, unary, Bind.bind, EStateM.bind, rx, write_eq]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
