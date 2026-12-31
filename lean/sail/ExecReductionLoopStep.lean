import ExecReductionLoopCode

/-! Both operand forms advance the left pointer. Only the vector
    path advances the right pointer. The scalar path keeps a1 live. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Stable (w t : Registers) :=
  ∀ i, i ≠ 11 → i ≠ 12 → i ≠ 13 → i ≠ 14 → i ≠ 18 → i ≠ 19 → t i = w i

structure Applied (k : Kind) (vector : Bool) (w t : Registers) (value : Nat) : Prop where
  stable : Stable w t
  left : t 18 = rv.plus (w 18) 1
  right : if vector then t 19 = rv.plus (w 19) 1 else t 11 = w 11
  result : t (accReg k vector) = value

def Stepped (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (k : Kind) (vector : Bool) (w : Registers) (m : RAM) (value : Nat) :=
  ∃ t n, Applied k vector w t value ∧ Link.AtPC text domain s n (start+branch k vector) t m

variable {domain : Nat → Prop} {v w t : Registers} {pc : Nat} {m : RAM}
  {p : Nat} {x y : UInt8} {xs : List UInt8} {vector : Bool}

theorem Stable.writer (held : Stable w t) (active : Writer domain v w pc m) :
    Writer domain v t pc m := by
  have same (i : Nat) (quiet : volatile i = false) (outside : i ∉ slots.map Prod.fst) :
      t i = w i := by
    simp [volatile] at quiet
    simp [slots] at outside
    apply held <;> omega
  refine ⟨⟨active.stack, (same 2 rfl (by decide)).trans active.sp, ?_, active.stored⟩,
    (held 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      active.machine,
    (held 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      active.dest⟩
  exact fun i quiet sp outside => (same i quiet outside).trans (active.fixed i quiet sp outside)

theorem firstByte (borrow : SourceOp.Borrow domain m p (x::xs)) :
    Mapped domain 1 (rv.plus p 0) ∧ readLE m 1 (rv.plus p 0) = x.toNat := by
  have bound := borrow.room
  rw [List.length_cons] at bound
  rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun i lo hi => borrow.mapped i lo (by rw [List.length_cons]; omega), borrow.bytes 0 x rfl⟩

def Operand (domain : Nat → Prop) (m : RAM) (w : Registers) (vector : Bool) (y : UInt8) :=
  if vector then Mapped domain 1 (rv.plus (w 19) 0) ∧ readLE m 1 (rv.plus (w 19) 0) = y.toNat
  else w 11 = y.toNat

theorem pairLoads.run {next : Nat → Nat → Trace} {dest : Nat}
    (left : SourceOp.Borrow domain m (w 18) (x::xs)) (right : Operand domain m w vector y)
    (back : Link.Reaches domain (next x.toNat y.toNat) m ⟨address dest, t, m⟩) :
    Link.Reaches domain (pairLoads vector rv w next) m ⟨address dest, t, m⟩ := by
  obtain ⟨mapped, byte⟩ := firstByte left
  refine Link.Reaches.load mapped byte ?_
  unfold Operand at right
  split
  · rename_i vec
    rw [if_pos vec] at right
    exact Link.Reaches.load right.1 right.2 back
  rename_i pivot
  rw [if_neg pivot] at right
  rwa [right]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
