import WalkAluCode

/-! Recover both selectors from one group word. The low bits cannot
carry into either selector group. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

def lhs (e : Nat) (x : UInt8) := e / 16 % 16 * 8 + x.toNat % 8
def rhs (e : Nat) (y : UInt8) := e % 16 * 8 + y.toNat % 8

def tag (a : Nat) : UInt8 := if a = 15 then 0x30 else a.toUInt8

def valid (e a b : Nat) : Prop :=
  e / 256 < 8 ∨ (¬ (18 ≤ a ∧ a ≤ 23) ∧ ¬ (18 ≤ b ∧ b ≤ 23))

instance (e a b : Nat) : Decidable (valid e a b) := by unfold valid; infer_instance

theorem decode_eq {e : Nat} {kind : UInt8} (entry : aluTable[Extensions.Alu.slot x y]? = some e)
    (op : Extensions.Alu.kinds[e / 256]? = some kind) :
    Extensions.Alu.decode x y =
      if valid e (lhs e x) (rhs e y) then some [kind,tag (lhs e x),tag (rhs e y)] else none := by
  simp only [Extensions.Alu.decode, entry, op, bind, Option.bind_some]
  by_cases h : valid e (lhs e x) (rhs e y)
  · rw [if_pos h]
    unfold valid lhs rhs at h
    simp only [guard, if_pos h]; rfl
  · rw [if_neg h]
    unfold valid lhs rhs at h
    simp only [guard, if_neg h]; rfl

private theorem bits (e : Nat) (small : e < 2560) :
    rv.mask (rv.right e 1) 120 = e / 16 % 16 * 8 ∧ rv.right (rv.left e 60) 57 = e % 16 * 8 := by
  exact (show ∀ i : Fin 2560, rv.mask (rv.right i.val 1) 120 = i.val / 16 % 16 * 8 ∧
    rv.right (rv.left i.val 60) 57 = i.val % 16 * 8 by decide +kernel) ⟨e,small⟩

private theorem selector (group n : Nat) :
    rv.join (group * 8) (rv.mask n 7) = group * 8 + n % 8 := by
  have mask : rv.mask n 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3
  rw [mask, Nat.mul_comm group 8]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 3) (b := n % 8) (by omega) group).symm

structure Fields (w : Registers) (e : Nat) (x y : UInt8) : Prop where
  word : w 10 = e
  mode : w 16 = e / 2048
  left : w 12 = lhs e x
  right : w 11 = rhs e y
  leftGroup : w 14 = e / 16 % 16 * 8
  rightGroup : w 13 = e % 16 * 8

theorem unpack_fields {e : Nat} (small : e < 2560) (left : w 12 = x.toNat)
    (right : w 11 = y.toNat) : Fields (unpack rv w e) e x y := by
  obtain ⟨l,r⟩ := bits e small
  refine ⟨rfl, Nat.shiftRight_eq_div_pow e 11, ?_, ?_, l, r⟩
  · change rv.join (rv.mask (rv.right e 1) 120) (rv.mask (w 12) 7) = _
    rw [l, left, selector]; rfl
  · change rv.join (rv.right (rv.left e 60) 57) (rv.mask (w 11) 7) = _
    rw [r, right, selector]; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
