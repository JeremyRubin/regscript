import ExecJoinRead

/-! Execute the first loop on the descriptor lengths alone. The total
  cannot wrap even when it exceeds the 520-byte output limit. -/
namespace RegScript.RV64.SailProof.BaseOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

private theorem sumLoop {acc : Nat} (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+119) w m)
    (live : Live domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (parts : Items domain v m i (x::xs)) (bound : n ≤ 64)
    (remaining : i+1+xs.length = n) (size : acc+x.length+xs.flatten.length < 2^64)
    (count : w 10 = n) (src : w 11 = base v+536+16 * i)
    (stop : w 12 = base v+536+16*n) (sum : w 18 = acc) :
    ∃ u k, Live domain v u pc m ∧ u 10 = n ∧ u 18 = acc+x.length+xs.flatten.length ∧
      Link.AtPC text domain s k (start+123) u m := by
  induction xs generalizing i x acc fuel w
  all_goals
    obtain ⟨width, len, value, rest⟩ := parts
    have top := live.stack.top
    have fitsSP := live.stack.fits 2
    let t := addLength rv w x.length
    have held : Live domain v t pc m := by
      unfold t addLength
      iterate 3 refine Live.set ?_ _ _ (by decide)
      exact live
    have ptr : t 11 = base v+536+16 * (i+1) := by
      change rv.plus (w 11) 16 = _
      rw [src]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have amount : t 18 = acc+x.length := by
      change rv.plus x.length (w 18) = _
      rw [sum]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+4)
        (if i+1 = n then start+123 else start+119) t m := by
      apply hit.then_segment image (by decide)
      rw [code.sum, src, show rv.plus (base v+536+16 * i) 0 = base v+536+16 * i from
        Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) len ?_
      dsimp only
      rw [show addLength rv w x.length 11 = _ from ptr, show addLength rv w x.length 12 = _ from stop]
      split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _
    simp only [List.length_cons, List.length_nil] at remaining
  case nil =>
    rw [if_pos (show i+1 = n by omega)] at next
    exact ⟨t, _, held, count, by simpa using amount, next⟩
  case cons y ys ih =>
    rw [if_neg (show i+1 ≠ n by omega)] at next
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at size ⊢
    exact ih next held rest (by omega) size count ptr stop amount

private theorem shift (bound : n ≤ 64) : rv.left n 4 = 16*n :=
  (show ∀ i : Fin 65, rv.left i.val 4 = 16 * i.val by decide +kernel) ⟨n, by omega⟩

theorem Code.measure (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+113) w m)
    (live : Live domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (parts : Parts domain v m xs) :
    if xs.flatten.length ≤ 520 then
      ∃ u k, Live domain v u pc m ∧ u 10 = xs.length ∧ u 18 = xs.flatten.length ∧
        Link.AtPC text domain s k (start+361) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have top := live.stack.top
  have fitsSP := live.stack.fits 2
  have startLoop : Link.AtPC text domain s (fuel+2)
      (if xs.length = 0 then start+360 else start+115) (put w 10 xs.length) m := by
    apply hit.then_segment image (by decide)
    rw [code.count, live.sp, show rv.plus (base v) 1560 = base v+1560 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) parts.count ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have held := live.set 10 xs.length (by decide)
  cases xs with
  | nil =>
    rw [if_pos (show ([] : List Bytes).length = 0 from rfl)] at startLoop
    rw [if_pos (by decide)]
    exact ⟨_, _, held.set 18 _ (by decide), rfl, rfl,
      startLoop.then_tail image (by decide) (code.empty rv _)⟩
  | cons x xs =>
    let n := (x::xs).length
    let t := initSum rv (put w 10 n)
    have cap : n ≤ 64 := parts.bound
    have size := parts.items.bound
    rw [List.flatten_cons, List.length_append] at size
    rw [if_neg (by simp)] at startLoop
    have go := startLoop.then_tail image (by decide) (code.first rv _)
    have active : Live domain v t pc m := by
      unfold t initSum
      iterate 4 refine Live.set ?_ _ _ (by decide)
      exact held
    have ptr : rv.plus (w 2) 536 = base v+536 := by
      rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
    have stop : t 12 = base v+536+16*n := by
      change rv.plus (rv.plus (w 2) 536) (rv.left n 4) = _
      rw [ptr, shift cap]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨u, _, ready, count, total, next⟩ := sumLoop (acc := 0) code image go active mapped
      parts.items cap (by simp [n, Nat.add_comm]) (by have := parts.bound; omega) rfl ptr stop rfl
    rw [Nat.zero_add] at total
    rw [List.flatten_cons, List.length_append]
    have check := code.limit rv u
    dsimp only at check
    rw [show put u 11 (rv.plus 0 520) 11 = 520 from rfl,
      show put u 11 (rv.plus 0 520) 18 = _ from total] at check
    split
    · rename_i fits
      rw [if_pos fits] at check
      exact ⟨_, _, ready.set 11 _ (by decide), count, total, next.then_tail image (by decide) check⟩
    rename_i bad
    rw [if_neg bad] at check
    have fail := next.then_tail image (by decide) check
    exact code.abort layout image (fail.then_tail image (by decide) (code.tooLong _))
      (ready.set 11 _ (by decide))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Join
