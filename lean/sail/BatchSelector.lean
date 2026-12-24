import BatchPair
import Link.Effects

/-! The signed word load cannot turn a nonzero selector into a
literal, or admit a length over 520 through unsigned comparison. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

def spanArgs (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 2) 48)) 10 (op.plus (w 8) 0)

structure Literal (code : List Insn) (l : Site) (take : Nat) : Prop where
  select : ∀ op w, runSegment code op 2 (l.start+52) w =
    .read 4 (op.plus (w 2) 68) fun x =>
      let t := put w 11 (op.signed 32 x)
      if t 11 = 0 then .tail (address (l.start+70)) t else .tail (address (l.start+54)) t
  size : ∀ op w, runSegment code op 3 (l.start+70) w =
    .read 4 (op.plus (w 2) 64) fun n =>
      let t := put (put w 11 (op.signed 32 n)) 10 (op.plus 0 520)
      if t 10 < t 11 then .tail (address l.reject) t else .tail (address (l.start+73)) t
  setup : ∀ op w, runSegment code op 4 (l.start+73) w =
    runSegment code op 2 (l.start+75) (spanArgs op w)
  target : Replay.callTarget code (l.start+75) = some (address take)
  mode : ∀ w, runSegment code rv 1 (l.start+77) w =
    if w 19 ≠ 0 then .tail (address (l.start+38)) w else .tail (address (l.start+78)) w
  execute : ∀ w, runSegment code rv 1 (l.start+78) w =
    if w 10 = 0 then .tail (address (l.start+38)) w else .tail (address (l.start+79)) w
  status : ∀ w, runSegment code rv 1 (l.start+38) w =
    if w 10 = 0 then .tail (address l.reject) w else .tail (address (l.start+39)) w

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d fuel take source n : Nat} {m : RAM}

theorem Literal.choose (layout : Literal (loadLinked text 0) l take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+52) w m) (state : Active domain v pc d w m)
    (stack : Mapped domain 176 (base v)) (stored : readLE m 4 (base v+68) = source) :
    let t := put w 11 (rv.signed 32 source)
    Active domain v pc d t m ∧ Link.AtPC text domain s (fuel+2)
      (if source = 0 then l.start+70 else l.start+54) t m := by
  refine ⟨state.move ((Fixed.refl w).put 11 _ (by decide)), ?_⟩
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  apply hit.then_segment image (k := 2) (by decide)
  rw [layout.select, state.sp,
    show rv.plus (base v) 68 = base v+68 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) stored ?_
  dsimp only
  have z : put w 11 (rv.signed 32 source) 11 = 0 ↔ source = 0 := by
    change sx 32 source = 0 ↔ _
    unfold sx
    split <;> omega
  by_cases zero : source = 0
  · rw [if_pos (z.mpr zero), if_pos zero]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_neg (mt z.mp zero), if_neg zero]
    exact Link.Reaches.tail _ _ _ _

theorem Literal.limit (layout : Literal (loadLinked text 0) l take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+70) w m) (state : Active domain v pc d w m)
    (stack : Mapped domain 176 (base v)) (stored : readLE m 4 (base v+64) = n) :
    let t := put (put w 11 (rv.signed 32 n)) 10 520
    Active domain v pc d t m ∧ (n ≤ 520 → t 11 = n) ∧
      Link.AtPC text domain s (fuel+3) (if n ≤ 520 then l.start+73 else l.reject) t m := by
  refine ⟨state.move (((Fixed.refl w).put 11 _ (by decide)).put 10 _ (by decide)), ?_, ?_⟩
  · intro small
    change sx 32 n = n
    unfold sx
    split <;> omega
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  apply hit.then_segment image (k := 3) (by decide)
  rw [layout.size, state.sp,
    show rv.plus (base v) 64 = base v+64 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) stored ?_
  dsimp only
  let t := put (put w 11 (rv.signed 32 n)) 10 (rv.plus 0 520)
  have large : t 10 < t 11 ↔ ¬ n ≤ 520 := by
    change 520 < sx 32 n ↔ _
    unfold sx
    split <;> omega
  by_cases ok : n ≤ 520
  · rw [if_neg (fun lt => large.mp lt ok), if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  · rw [if_pos (large.mpr ok), if_neg ok]
    exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
