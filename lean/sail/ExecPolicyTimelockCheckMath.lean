import ExecPolicyTimelockCheckCode

/-! Version uses an unsigned branch on a sign-extended word. The
  sequence disable flag is the sign bit of that word. For an enabled
  sequence, the remaining tests use bit 22 and the low 16 bits. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 160000

theorem finalSequence (s : UInt32) :
    rv.signed 32 s.toNat = 2^64-1 ↔ s.toNat = 0xffffffff := by
  have := s.toNat_lt
  change sx 32 s.toNat = _ ↔ _
  unfold sx
  split <;> omega

theorem oldVersion (x : Nat) : rv.signed 32 x < 2 ↔ x < 2 := by
  change sx 32 x < 2 ↔ _
  unfold sx
  split <;> omega

theorem disabledSequence (s : UInt32) :
    rv.signedKey (rv.signed 32 s.toNat) < rv.signedKey 0 ↔ ¬s.toNat < 2^31 := by
  let n := rv.signed 32 s.toNat
  have bound := s.toNat_lt
  have fits : n < 2^64 := by
    change sx 32 s.toNat < _
    unfold sx
    split <;> omega
  have key := signedKey_eq (BitVec.ofNat 64 n)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at key
  rw [show rv.signedKey 0 = 2^63 from rfl]
  change rv.signedKey n < _ ↔ _
  have sign : n < 2^63 ↔ s.toNat < 2^31 := by
    change sx 32 s.toNat < _ ↔ _
    unfold sx
    split <;> omega
  split at key <;> omega

private theorem clockBit (s : Nat) :
    rv.mask s (2^22) = if s.testBit 22 then 2^22 else 0 := by
  change s &&& 2^22 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  split
  · rw [Nat.testBit_two_pow]
    by_cases ix : i = 22
    · subst i
      simp_all
    simp [Ne.symm ix]
  by_cases ix : i = 22
  · subst i
    simp_all
  simp [Ne.symm ix]

private theorem clockMode (kind : UInt8) (valid : kind = 0x12 ∨ kind = 0x1d) :
    rv.ltU (rv.plus kind.toNat (2^64-29)) 1 = (kind == 0x1d).toNat := by
  simp only [rv, add, sltu]
  rcases valid with rfl | rfl
  · rw [if_neg (by decide)]
    rfl
  rw [if_pos (by decide)]
  rfl

private theorem testClock.inputs (op : Alu) (w : Registers) :
    testClock op w 11 = op.ltU (op.plus (w 18) (2^64-29)) 1 ∧
    testClock op w 10 = op.ltU (op.mask (w 13) (2^22)) 1 := ⟨rfl, rfl⟩

theorem wrongClock {w : Registers} {kind : UInt8} {s : Nat}
    (tag : w 18 = kind.toNat) (seq : w 13 = s) (valid : kind = 0x12 ∨ kind = 0x1d) :
    testClock rv w 11 = testClock rv w 10 ↔
      (s.testBit 22 == (kind == 0x1d)) = false := by
  obtain ⟨mode, bit⟩ := testClock.inputs rv w
  rw [tag, clockMode kind valid] at mode
  rw [seq, clockBit] at bit
  rw [mode, bit]
  cases (kind == 0x1d) <;> cases s.testBit 22 <;> decide

theorem compareAmount (lock n : Nat) :
    rv.xor (rv.ltU lock n) 1 = (decide (n ≤ lock)).toNat := by
  change rv.xor (if lock < n then 1 else 0) 1 = _
  split
  · rw [decide_eq_false (by omega : ¬n ≤ lock)]
    rfl
  rw [decide_eq_true (by omega : n ≤ lock)]
  rfl

theorem testRelative.value {w : Registers} {s n : Nat} (seq : w 13 = s) (value : w 12 = n) :
    testRelative rv w 10 = (decide (n ≤ s % 65536)).toNat := by
  change rv.xor (rv.ltU (rv.right (rv.left (w 13) 48) 48) (w 12)) 1 = _
  have mask : rv.right (rv.left s 48) 48 = s % 65536 := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [seq, value, mask, compareAmount]

theorem testHeight.value {w : Registers} {n : Nat} (lock : Nat) (value : w 12 = n) :
    testHeight rv w lock 10 = (decide (n ≤ lock) && decide (lock < 500000000)).toNat := by
  change rv.mask (rv.ltU lock 500000000) (rv.xor (rv.ltU lock (w 12)) 1) = _
  rw [value, compareAmount]
  change rv.mask (if lock < 500000000 then 1 else 0) _ = _
  split
  · rw [decide_eq_true (by assumption : lock < 500000000)]
    cases decide (n ≤ lock) <;> rfl
  rw [decide_eq_false (by assumption : ¬lock < 500000000)]
  cases decide (n ≤ lock) <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
