import ExecPolicyScriptDecodeReturn

/-! A magnitude of exactly 2^63 is valid only with the sign set.
  The comparison and three Boolean instructions enforce this bound. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

def answer (neg : Bool) (x : UInt64) :=
  if VM.CPolicyWord.fits neg x then some (finishWord neg x) else none

private theorem flag_zero (value : w 13 = x.toNat) (limit : w 11 = 2^63)
    (sign : w 14 = neg.toNat) :
    flag rv w 11 = 0 ↔ x.toNat = 2^63 ∧ neg = false := by
  have diff : x.toNat ^^^ 2^63 = 0 ↔ x.toNat = 2^63 := by
    constructor
    · intro eq
      have h := congrArg (fun n : Nat => n ^^^ 2^63) eq
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h
      exact h
    intro eq
    rw [eq, Nat.xor_self]
  change ((sltu 0 (w 13 ^^^ w 11) ||| w 14) &&& 1) = 0 ↔ _
  rw [value, limit, sign, sltu]
  by_cases eq : x.toNat = 2^63
  · rw [diff.mpr eq, if_neg (by decide), eq]
    cases neg <;> decide
  have nz := Nat.pos_of_ne_zero (mt diff.mp eq)
  simp only [if_pos nz, eq, false_and]
  cases neg <;> decide

theorem Code.finish (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+37) w m) (caller : Caller v pc)
    (kept : Preserved v w) (ptr : w 12 = dst) (room : dst+8 < 2^64)
    (value : w 13 = x.toNat) (sign : w 14 = neg.toNat) :
    Result text domain s v m pc dst (answer neg x) := by
  let t := put (put (put w 11 (2^64-1)) 11 (2^63)) 10 0
  have test : runSegment (loadLinked text 0) rv 4 (site+37) w =
      if 2^63 < w 13 then .tail (address (site+50)) t else .tail (address (site+41)) t :=
    code.limit rv w
  rw [value] at test
  have stored : Preserved v t := by
    unfold t
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact kept
  unfold answer
  by_cases high : 2^63 < x.toNat
  · have bad : ¬VM.CPolicyWord.fits neg x := by
      cases neg <;> simp [VM.CPolicyWord.fits, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega
    rw [if_pos high] at test
    rw [if_neg bad]
    exact code.fail image (hit.then_tail image (by decide) test) caller stored rfl
  rw [if_neg high] at test
  have check := hit.then_tail image (by decide) test
  have flags := code.fits rv t
  have tracked : Preserved v (flag rv t) := by
    unfold flag
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact stored
  have cond := flag_zero (w := t) value rfl sign
  by_cases ok : VM.CPolicyWord.fits neg x
  · have bit : flag rv t 11 ≠ 0 := by
      rw [Ne, cond]
      cases neg <;> simp [VM.CPolicyWord.fits, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at ok ⊢ <;> omega
    rw [if_pos ok]
    rw [if_neg bit] at flags
    exact code.applySign image (check.then_tail image (by decide) flags) caller tracked ptr room value sign
  have bit : flag rv t 11 = 0 := by
    rw [cond]
    cases neg <;> simp [VM.CPolicyWord.fits, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at ok ⊢ <;> omega
  rw [if_neg ok]
  rw [if_pos bit] at flags
  exact code.fail image (check.then_tail image (by decide) flags) caller tracked rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
