import ExecPolicyScriptDecodeFinish

/-! Relate the reverse fold of the specification to the low-to-high
  shifts of the linked helper, including a ninth sign-only byte. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

/-- The high digit is the only byte with a sign bit. -/
def magnitude : Bytes → UInt8 → Nat
  | [], b => (b % 128).toNat
  | x::tail, b => x.toNat + 256*magnitude tail b

theorem magnitude.fold (xs : Bytes) (top : UInt8) :
    xs.reverse.foldl appendDigit (top%128).toUInt64 = (magnitude xs top).toUInt64 := by
  induction xs with
  | nil =>
    apply UInt64.toNat.inj
    simp [magnitude]
    omega
  | cons b xs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    change appendDigit _ b = _
    rw [magnitude, Nat.mul_comm, Nat.add_comm]
    apply UInt64.toNat.inj
    simp [appendDigit, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod, Nat.mul_mod]

theorem decode_last (xs : Bytes) (top : UInt8) (bound : xs.length ≤ 8) :
    decodeBits (xs ++ [top]) =
      if xs.length < 8 ∨ top % 128 = 0 then
        answer (decide (128 ≤ top)) (magnitude xs top).toUInt64
      else none := by
  simp only [decodeBits, List.length_append, List.length_singleton, if_pos (show xs.length+1 ≤ 9
    by omega), List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
    List.length_reverse, magnitude.fold, answer]

theorem digit.append (b : UInt8) (small : acc < 256 ^ i) (limit : i < 8) :
    let next := acc + 256 ^ i*b.toNat
    rv.join (rv.left b.toNat (8 * i%64)) acc = next ∧ next < 256^(i+1) := by
  have pow : 2^(8 * i) = 256 ^ i := by rw [Nat.pow_mul]
  have fits : acc + 256 ^ i*b.toNat < 256^(i+1) := by
    have inc := Nat.mul_le_mul_left (256 ^ i) (show b.toNat+1 ≤ 256 from b.toNat_lt)
    rw [Nat.mul_add, Nat.mul_one] at inc
    rw [Nat.pow_succ]
    omega
  refine ⟨?_, fits⟩
  have room : 256^(i+1) ≤ 2^64 :=
    Nat.pow_le_pow_right (n := 256) (by decide) (show i+1 ≤ 8 by omega)
  have sh : b.toNat <<< (8 * i) < 2^64 := by
    rw [Nat.shiftLeft_eq, pow, Nat.mul_comm]
    omega
  change slli _ _ ||| acc = _
  rw [slli, Nat.mod_eq_of_lt (show 8 * i < 64 by omega), Nat.mod_eq_of_lt sh,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rwa [pow]), Nat.shiftLeft_eq, pow, Nat.mul_comm,
    Nat.add_comm]

theorem digit.mask (b : UInt8) :
    rv.mask 127 b.toNat = (b%128).toNat ∧ rv.mask 255 b.toNat = b.toNat ∧
      rv.mask b.toNat 127 = (b%128).toNat ∧
      rv.ltU (rv.signedKey (rv.signed 8 b.toNat)) (rv.signedKey 0) =
        (decide (128 ≤ b)).toNat :=
  (show ∀ i : Fin 256, let d := UInt8.ofFin i
    rv.mask 127 i.val = (d%128).toNat ∧ rv.mask 255 i.val = d.toNat ∧
      rv.mask i.val 127 = (d%128).toNat ∧
      rv.ltU (rv.signedKey (rv.signed 8 i.val)) (rv.signedKey 0) =
        (decide (128 ≤ d)).toNat by decide +kernel) b.toFin

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
