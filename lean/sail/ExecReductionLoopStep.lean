import ExecReductionLoopCode

/-! One reduction iteration may modify the two pointers, accumulator
  and its two temporaries. The loop branches after both pointer increments. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

def Stable (w t : Registers) :=
  ∀ i, i ≠ 5 → i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → t i = w i

structure Applied (mode : Mode) (w t : Registers) (value : Nat) : Prop where
  stable : Stable w t
  left : t 13 = rv.plus (w 13) 1
  right : t 16 = rv.plus (w 16) 1
  result : t 14 = value
  next : t (accumulator mode) = value

def Stepped (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (mode : Mode) (w : Registers) (m : RAM) (value : Nat) :=
  ∃ t n, Applied mode w t value ∧ Link.AtPC text domain s n (start+head mode-1) t m

variable {domain : Nat → Prop} {v w t : Registers} {pc : Nat} {m : RAM}
  {p : Nat} {x : UInt8} {xs : List UInt8}

theorem Stable.caller (held : Stable w t) (active : ByteCaller domain v w pc m) :
    ByteCaller domain v t pc m := by
  have regs : Preserved w t := by
    intro i quiet
    simp [volatile] at quiet
    exact held i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨active.toFrame.keep regs (fun _ _ _ => rfl), (regs 8 rfl).trans active.machine,
    (regs 9 rfl).trans active.dest, (regs 18 rfl).trans active.reader⟩

theorem firstByte (borrow : SourceOp.Borrow domain m p (x::xs)) :
    Mapped domain 1 (rv.plus p 0) ∧ readLE m 1 (rv.plus p 0) = x.toNat := by
  have bound := borrow.room
  rw [List.length_cons] at bound
  rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun i lo hi => borrow.mapped i lo (by rw [List.length_cons]; omega), borrow.bytes 0 x rfl⟩

theorem subtract {a b : Nat} (fits : a < 256) (valid : b ≤ a) :
    rv.minus a b = a-b := by
  change (a+2^64-b)%2^64 = _
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
