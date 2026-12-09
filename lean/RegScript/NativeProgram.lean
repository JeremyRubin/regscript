import RegScript.NativeMachine
import RegScript.Refinement

namespace RegScript.Native.Resident
open VM

/-- Straight-line fragment for which both the dispatch and the operands
run against this physical state relation. -/
inductive Word where
  | read (dst : Fin 16) (count : UInt8)
  | sighash (dst : Fin 16) (flag : UInt8)

def Word.instr (pc : Nat) : Word → Wire.Instr
  | .read dst n => .op pc (UInt8.ofNat dst.val) [n]
  | .sighash dst flag => .op pc (UInt8.ofNat (208 + dst.val)) [flag]

def Word.run (ctx : Context) (s : Resident) : Word → Option Resident
  | .read dst n => s.read (UInt8.ofNat dst.val) n
  | .sighash dst flag => (s.debit 1).bind fun paid => paid.sighash ctx (UInt8.ofNat (208 + dst.val)) flag

theorem Word.step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (word : Word) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (word.run ctx s) (execInstr ctx frame (word.instr pc) s.view) := by
  cases word with
  | read dst n =>
    have small : dst.val < 256 := by omega
    exact read_step h frame pc _ _ (by rw [UInt8.toNat_ofNat_of_lt' small]; exact dst.isLt)
  | sighash dst flag =>
    have small : 208 + dst.val < 256 := by omega
    have family : (UInt8.ofNat (208 + dst.val)).toNat / 16 = 13 := by
      rw [UInt8.toNat_ofNat_of_lt' small]; omega
    simp only [run, instr, execInstr, family, Nat.reduceEqDiff, if_false, ← debit_view]
    cases paid : s.debit 1 with
    | none => exact .none
    | some state => exact sighash_body (debit_valid h paid) _ _ _ family

/-- Compose arbitrary interleavings in one live workspace, including
repeated digest-cache hits and pushes into recycled slots. -/
theorem run_words {ctx : Context} {budget : UInt32} (frame : ExecFrame)
    (code : List (Nat × Word)) {s : Resident} (h : s.Valid ctx budget) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (code.foldlM (fun st w => w.2.run ctx st) s)
      (execCode ctx frame (code.map fun w => w.2.instr w.1) s.view) := by
  induction code generalizing s with
  | nil => exact .some ⟨h, rfl⟩
  | cons first tail ih =>
    simp only [List.foldlM_cons, List.map_cons, execCode]
    apply Refinement.bind_related (first.2.step h frame first.1)
    rintro next _ ⟨ok, rfl⟩
    exact ih ok

end RegScript.Native.Resident
