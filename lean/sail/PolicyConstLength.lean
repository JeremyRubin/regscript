import PolicyConstCode

/-! Read the literal length into the policy frame. A failed decode
  may already have advanced the CompactSize cursor. The width guard
  rejects values above 520 before reading the remaining budget. -/
namespace RegScript.RV64.SailProof.PolicyOp.Const

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take fuel addr p len size : Nat} {bs : List UInt8}

def parsed (v : Registers) (p len : Nat) (bs : List UInt8) (m : RAM) :=
  Compact.after (v 11) (base v+560) p len bs m

theorem parsed.keep {k : Nat} (stack : Stack domain v pc)
    (scratch : k < base v ∨ v 2 ≤ k) (pos : k < v 11+16 ∨ v 11+24 ≤ k) :
    parsed v p len bs m k = m k := by
  have := stack.top
  exact Compact.outside _ pos (by omega)

private theorem reject (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+988) w m)
    (frame : Frame domain v w pc m) (zero : w 12 = 0) :
    Answer text domain s v pc m false := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  rw [zero] at result
  exact ⟨_, t, held, result, out⟩

theorem Code.bound (code : Code (loadLinked text 0) policy compact take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+203) w m)
    (active : Active domain v w pc m) (zero : w 12 = 0)
    (width : readLE m 8 (base v+560) = size) :
    if 520 < size then Answer text domain s v pc m false
    else ∃ t, Active domain v t pc m ∧ t 11 = size ∧
      Link.AtPC text domain s (fuel+3) (policy+206) t m := by
  let t := put (put w 11 size) 10 520
  have := active.stack.top
  have := active.stack.fits 2
  have next : Link.AtPC text domain s (fuel+3)
      (if 520 < size then policy+988 else policy+206) t m := by
    apply hit.then_segment image (by decide)
    rw [code.width, active.sp,
      show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) width ?_
    dsimp only
    change Link.Reaches _ (if 520 < size then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame : Frame domain v t pc m := (active.put 11 size (by decide)).put 10 520 (by decide)
  split
  · rename_i large
    rw [if_pos large] at next
    exact reject layout image next frame zero
  rename_i small
  rw [if_neg small] at next
  exact ⟨_, ⟨frame, active.machine, active.dest, active.kind, active.reader⟩, rfl, next⟩

theorem Linked.read (linked : Linked text bytes addr policy compact take)
    (layout : Layout (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel (policy+195) w m)
    (active : Active domain v w pc m) (kind : v 12 = 0) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    let a := parsed v p len bs m
    match VM.readCompact bs with
    | none => Answer text domain s v pc a false
    | some (n,rest) =>
      if 520 < n then Answer text domain s v pc a false
      else ∃ f t, Active domain v t pc a ∧ t 11 = n ∧ OperandReader (v 11) p len a rest ∧
        Link.AtPC text domain s f (policy+206) t a := by
  have image := linked.length.toImage
  have gate := linked.code.input w
  rw [if_pos (active.kind.trans kind)] at gate
  have setup := (hit.then_tail image (by decide) gate).then_tail image (by decide)
    (linked.code.length rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call linked.code.read _)
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put (put w 11 (rv.plus (w 2) 560)) 10 (rv.plus (w 19) 0)) 1 (address (policy+201))
  have reader : t 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dest : t 11 = base v+560 := by
    change rv.plus (w 2) 560 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, kept, ok, back, result⟩ := operand_compact (pc := policy+201) linked.length call
    rfl reader dest header wire input (by omega) (by omega) (by omega)
  let a := parsed v p len bs m
  have args : Frame domain v t pc m :=
    ((active.put 11 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have frame : Frame domain v (put u 12 0) pc a := by
    apply Frame.put _ _ _ (by decide)
    exact args.keep kept (fun i lo hi => Compact.outside i (by omega) (by omega))
  have status := linked.code.valid rv u
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at ok
    rw [if_pos (show u 10 = 0 from ok)] at status
    exact reject layout image (back.then_tail image (by decide) status) frame rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [read] at ok
    rw [if_neg (show u 10 ≠ 0 by have : u 10 = 1 := ok; omega)] at status
    obtain ⟨reader', value⟩ := result _ _ read
    have live : Active domain v (put u 12 0) pc a :=
      ⟨frame, (kept 8 rfl).trans active.machine, (kept 9 rfl).trans active.dest,
        (kept 18 rfl).trans active.kind, (kept 19 rfl).trans active.reader⟩
    have step := linked.code.bound layout image (back.then_tail image (by decide) status) live rfl value
    by_cases big : 520 < n
    · rw [if_pos big] at step
      simpa only [parsed, big, ↓reduceIte] using step
    rw [if_neg big] at step
    obtain ⟨r, final, sizeEq, next⟩ := step
    simp only [big, ↓reduceIte]
    exact ⟨_, r, final, sizeEq, reader', next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Const
