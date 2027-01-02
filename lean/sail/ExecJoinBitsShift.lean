import ExecJoinBitsShiftFit
import ExecDigitsChargeCheck
import ExecPolicySizeTail

/-! A shift by 64 skips the RV64 shift instructions and accepts only
  a zero high word. Both paths pass the mathematical result and the
  requested byte width to the same writer. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinBitsShift

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w u : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start word byte fuel a b shift : Nat} {l r x : UInt8} {ok : Bool}

private theorem combined (code : JoinBitsShift (loadLinked text 0) start word)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+192) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (fields : JoinFields w l r x) (amount : readLE m 1 (base v+1559) = shift) (high : w 11 = a)
    (low : w 12 = b) (small : shift ≤ 64) (right : b < 2^64) :
    if b < 2^shift ∧ a*2^shift+b < 2^64 then
      ∃ u n, Writer domain v u pc m ∧ JoinFields u l r x ∧ u 12 = a*2^shift+b ∧
        Link.AtPC text domain s n (start+533) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let t := put (put w 13 shift) 10 64
  have held : Writer domain v t pc m :=
    ⟨(active.put 13 _ (by decide)).put 10 _ (by decide), active.machine, active.dest⟩
  have saved : JoinFields t l r x := ⟨fields.raw, fields.high, fields.low⟩
  have := active.stack.top
  have := active.stack.fits 2
  have branch : Link.AtPC text domain s (fuel+3)
      (if shift ≠ 64 then start+525 else start+195) t m := by
    apply hit.then_segment image (by decide)
    rw [code.amount, active.sp, show rv.plus (base v) 1559 = base v+1559 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) amount ?_
    change Link.Reaches domain (if shift ≠ 64 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases full : shift = 64
  · rw [if_neg (fun ne => ne full)] at branch
    have test := code.full t
    rw [show t 11 = a from high] at test
    rw [full]
    by_cases zero : a = 0
    · rw [if_neg (fun ne => ne zero)] at test
      rw [zero, Nat.zero_mul, Nat.zero_add, if_pos ⟨right, right⟩]
      have accepted := branch.then_tail image (by decide) test
      exact ⟨t, _, held, saved, low, accepted.then_tail image (by decide) (code.skip _)⟩
    rw [if_pos zero] at test
    rw [if_neg (by omega)]
    exact DigitsCharge.reject byteCode layout image (branch.then_tail image (by decide) test)
      held.toFrame
  rw [if_pos full] at branch
  exact code.shifted layout image branch held saved rfl high low (by omega)

private theorem widthBit (b : UInt8) :
    rv.right b.toNat 7 = (b/128).toNat ∧
    rv.mask (rv.right b.toNat 6) 2 = 2*(b/128).toNat ∧
    rv.mask (rv.right b.toNat 5) 4 = 4*(b/128).toNat ∧
    (b/128 = 0 ∨ b/128 = 1) :=
  (show ∀ i : Fin 256, let z := UInt8.ofFin i
    rv.right z.toNat 7 = (z/128).toNat ∧
    rv.mask (rv.right z.toNat 6) 2 = 2*(z/128).toNat ∧
    rv.mask (rv.right z.toNat 5) 4 = 4*(z/128).toNat ∧
    (z/128 = 0 ∨ z/128 = 1) by decide +kernel) b.toFin

theorem widthBounds (l r x : UInt8) :
    1 ≤ (joinWidth l r x).toNat ∧ (joinWidth l r x).toNat ≤ 8 := by
  unfold joinWidth
  rcases (widthBit l).2.2.2 with hl | hl <;>
    rcases (widthBit r).2.2.2 with hr | hr <;>
    rcases (widthBit x).2.2.2 with hx | hx <;> rw [hl,hr,hx] <;> decide

private theorem widthValue (fields : JoinFields w l r x) :
    widthRegs rv w 13 = (joinWidth l r x).toNat := by
  change rv.plus (rv.join (rv.join (rv.right (w 19) 7) (rv.mask (rv.right (w 20) 6) 2))
    (rv.mask (rv.right (w 18) 5) 4)) 1 = _
  rw [fields.high, fields.low, fields.raw, (widthBit l).1, (widthBit r).2.1,
    (widthBit x).2.2.1, joinWidth]
  rcases (widthBit l).2.2.2 with hl | hl <;>
    rcases (widthBit r).2.2.2 with hr | hr <;>
    rcases (widthBit x).2.2.2 with hx | hx <;> rw [hl,hr,hx] <;> rfl

theorem run (code : JoinBitsShift (loadLinked text 0) start word)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+192) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (fields : JoinFields w l r x) (amount : readLE m 1 (base v+1559) = shift)
    (high : w 11 = a) (low : w 12 = b)
    (small : shift ≤ 64) (_left : a < 2^64) (right : b < 2^64) :
    if b < 2^shift ∧ a*2^shift+b < 2^64 then
      ∃ u n, Writer domain v u pc m ∧ (∀ i, u i < 2^64) ∧ u 1 = address (start+546) ∧
        u 10 = v 10 ∧ u 11 = v 13 ∧ u 12 = a*2^shift+b ∧ u 13 = (joinWidth l r x).toNat ∧ u 14 = 0 ∧
        Link.AtPC text domain s n word u m
    else PolicyOp.Answer text domain s v pc m false := by
  have result := code.combined byteCode layout image hit active mapped fields amount high low small right
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨t, n, caller, saved, value, next⟩ := result
    let z := widthRegs rv t
    have width := next.then_tail image (by decide) (code.width rv t)
    have setup := code.args rv z
    rw [show z 8 = v 10 from caller.machine, show z 9 = v 13 from caller.dest,
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (caller.stack.fits _),
      show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (caller.stack.fits _)] at setup
    let prepared := put (put (put z 10 (v 10)) 11 (v 13)) 14 0
    let out := put prepared 1 (address (start+546))
    have args := width.then_tail image (by decide) setup
    have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
    have held : Frame domain v out pc m := by
      unfold out prepared z widthRegs
      iterate 12 refine Frame.put ?_ _ _ (by decide)
      exact caller.toFrame
    refine ⟨out, _, ⟨held, caller.machine, caller.dest⟩,
      PolicyOp.Size.AtWord.fits call held.stack.fits ?_, rfl, rfl, rfl, value, widthValue saved, rfl,
      call⟩
    intro i outside
    exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  rename_i invalid
  rw [if_neg invalid] at result
  exact result

theorem finish {r : RAM} (code : JoinBitsShift (loadLinked text 0) start word)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (active : Writer domain v u pc m)
    (result : PolicyOp.Answer text domain s u (start+546) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain s v pc r ok := by
  obtain ⟨_, t, kept, status, hit⟩ := result
  have frame := active.toFrame.keep kept (a := r) (fun i lo hi => same i (by rw [active.sp]; omega) hi)
  obtain ⟨_, saved, bit, done⟩ :=
    frame.finish layout image (hit.then_tail image (by decide) (code.resume t))
  exact ⟨_, _, saved, bit.trans status, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinBitsShift
