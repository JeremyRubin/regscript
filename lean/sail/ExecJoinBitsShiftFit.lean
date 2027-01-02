import ExecJoinBitsShiftCode
import ExecJoinBitsReadCode
import ExecPolicyVerifyExit

/-! For shifts below 64 the two right shifts test exactly the low
  field bound and the remaining space in a 64-bit result. The fields
  occupy disjoint bits, so the final OR agrees with addition. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinBitsShift

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start word fuel a b shift : Nat}

private theorem within (small : shift < 64) (low : b < 2^shift) :
    a ≤ rv.right (2^64-1) shift ↔ a*2^shift+b < 2^64 := by
  have pos := Nat.two_pow_pos shift
  have scale : 2^64 = 2^(64-shift) * 2^shift := by rw [← Nat.pow_add]; congr 1; omega
  have quotient : (a*2^shift+b)/2^shift = a := by
    rw [Nat.mul_comm a _, Nat.mul_add_div pos, Nat.div_eq_of_lt low, Nat.add_zero]
  change a ≤ (2^64-1) >>> shift ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le pos,
    show a*2^shift ≤ 2^64-1 ↔ a*2^shift < 2^64 by omega,
    scale, Nat.mul_lt_mul_right pos, ← Nat.div_lt_iff_lt_mul pos, quotient]

private theorem value (low : b < 2^shift) (fit : a*2^shift+b < 2^64) :
    rv.join (rv.left a shift) b = a*2^shift+b := by
  change ((a <<< shift) % 2^64) ||| b = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt low]

private theorem reject (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+739) w m) (held : Frame domain v w pc m)
    (zero : w 10 = 0) : PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, kept, result, done⟩ := held.finish layout image hit
  exact ⟨_, _, kept, result.trans zero, done⟩

theorem shifted (code : JoinBitsShift (loadLinked text 0) start word)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+525) w m)
    (active : Writer domain v w pc m)
    {l r x : UInt8} (fields : JoinFields w l r x) (amount : w 13 = shift) (high : w 11 = a)
    (low : w 12 = b) (small : shift < 64) :
    if b < 2^shift ∧ a*2^shift+b < 2^64 then
      ∃ u n, Writer domain v u pc m ∧ JoinFields u l r x ∧ u 12 = a*2^shift+b ∧
        Link.AtPC text domain s n (start+533) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let t := put (put w 14 (rv.right b shift)) 10 0
  have frame : Frame domain v t pc m :=
    (active.toFrame.put 14 _ (by decide)).put 10 _ (by decide)
  have clean : rv.right b shift = 0 ↔ b < 2^shift := by
    change b >>> shift = 0 ↔ _
    rw [Nat.shiftRight_eq_div_pow]
    simp [Nat.div_eq_zero_iff]
  have test := code.low rv w
  dsimp only at test
  rw [amount, low, Nat.mod_eq_of_lt small] at test
  by_cases good : b < 2^shift
  · rw [if_neg (fun ne => ne (clean.mpr good))] at test
    have next : Link.AtPC text domain s (fuel+3) (start+528) t m :=
      hit.then_tail image (by decide) test
    let r := put (put t 14 (2^64-1)) 14 (rv.right (2^64-1) shift)
    have held : Frame domain v r pc m := (frame.put 14 _ (by decide)).put 14 _ (by decide)
    have check := code.high rv t
    dsimp only at check
    rw [show t 13 = shift from amount, show t 11 = a from high, Nat.mod_eq_of_lt small,
      show rv.plus 0 (2^64-1) = 2^64-1 by rfl] at check
    by_cases fit : a*2^shift+b < 2^64
    · rw [if_pos ⟨good, fit⟩]
      rw [if_neg (Nat.not_lt_of_ge ((within small good).mpr fit))] at check
      have passed : Link.AtPC text domain s (fuel+3+3) (start+531) r m :=
        next.then_tail image (by decide) check
      have combine := code.join rv r
      dsimp only at combine
      rw [show r 13 = shift from amount, show r 11 = a from high, show r 12 = b from low,
        Nat.mod_eq_of_lt small, value good fit] at combine
      exact ⟨_, _, ⟨(held.put 10 _ (by decide)).put 12 _ (by decide), active.machine,
        active.dest⟩, ⟨fields.raw, fields.high, fields.low⟩, rfl, passed.then_tail image (by decide) combine⟩
    rw [if_neg (fun h => fit h.2)]
    rw [if_pos (Nat.lt_of_not_ge (mt (within small good).mp fit))] at check
    exact reject layout image (next.then_tail image (by decide) check) held rfl
  rw [if_neg (fun h => good h.1)]
  rw [if_pos (mt clean.mp good)] at test
  exact reject layout image (hit.then_tail image (by decide) test) frame rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinBitsShift
