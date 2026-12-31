import ExecShaABI

/-! Only the low 32 bits of a SHA word are significant. The RV64
  compiler freely mixes sign-extending word loads and 64-bit arithmetic. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev word (x : Nat) := UInt32.ofNat x

theorem word.low (x : Nat) : rv.low x = (word x).toNat := rfl

theorem word.signed (x : Nat) : word (rv.signed 32 x) = word x := by
  apply UInt32.toNat.inj
  change sx 32 x % 2^32 = x % 2^32
  unfold sx
  split
  · rfl
  rw [Nat.add_mod, show (2^64-2^32) % 2^32 = 0 by decide, Nat.zero_add, Nat.mod_mod]

theorem word.wrap (x : Nat) : word (x % 2^64) = word x := by
  apply UInt32.toNat.inj
  exact Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide)

theorem word.plus (x y : Nat) : word (rv.plus x y) = word x + word y :=
  (word.wrap _).trans (UInt32.ofNat_add _ _)

theorem word.xor (x y : Nat) : word (rv.xor x y) = word x ^^^ word y :=
  UInt32.ofNat_xor x y

theorem word.mask (x y : Nat) : word (rv.mask x y) = word x &&& word y :=
  UInt32.ofNat_and x y

theorem word.join (x y : Nat) : word (rv.join x y) = word x ||| word y :=
  UInt32.ofNat_or x y

theorem word.left (x n : Nat) (small : n < 32) :
    word (rv.left x n) = word x <<< word n :=
  (word.wrap _).trans (UInt32.ofNat_shiftLeft _ _ small)

theorem word.shift (x n : Nat) (small : n < 32) :
    word (rv.shift x n) = word x >>> word n := by
  change word (rv.signed 32 ((x%2^32) >>> (n%32))) = _
  rw [word.signed, Nat.mod_eq_of_lt small]
  apply UInt32.toNat.inj
  have exactN : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftRight, exactN, Nat.mod_eq_of_lt small]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide)))

theorem word.right (x : UInt32) (n : Nat) (small : n < 32) :
    word (rv.right x.toNat n) = x >>> word n := by
  apply UInt32.toNat.inj
  have exactN : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftRight, exactN, Nat.mod_eq_of_lt small]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.toNat_lt)

theorem word.ofWord (x : UInt32) : word x.toNat = x := by simp [word]

theorem word.zero : word 0 = 0 := rfl

theorem word.choose (e f g : UInt32) :
    ((f ^^^ g) &&& e) ^^^ g = Hash.nativeWords.choose e f g := by
  change _ = (e &&& f) ^^^ ((~~~e) &&& g)
  apply UInt32.toBitVec_inj.1
  ext i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  generalize e.toBitVec[i] = a, f.toBitVec[i] = b, g.toBitVec[i] = c
  cases a <;> cases b <;> cases c <;> decide

theorem word.majority (a b c : UInt32) :
    ((b ^^^ c) &&& a) ^^^ (b &&& c) = Hash.nativeWords.majority a b c := by
  change _ = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  apply UInt32.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_xor, UInt32.toNat_and, Nat.testBit_xor, Nat.testBit_and]
  generalize a.toNat.testBit i = x, b.toNat.testBit i = y, c.toNat.testBit i = z
  cases x <;> cases y <;> cases z <;> decide

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha
