import ExecJoinRead

/-! Execute the first loop on the descriptor lengths alone. The total
  cannot wrap even when it exceeds the 520-byte output limit. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {tag : UInt8} {x pre : Bytes} {xs : List Bytes}

private theorem sumLoop {acc : Nat} (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+158) w m)
    (live : Live domain v w pc m tag) (mapped : Mapped domain 3904 (base v))
    (parts : Items domain v m i (x::xs)) (bound : n ≤ 64)
    (remaining : i+1+xs.length = n) (size : acc+x.length+xs.flatten.length < 2^64)
    (count : w 10 = n) (src : w 11 = base v+1248+16 * i)
    (stop : w 12 = base v+1248+16*n) (sum : w 18 = acc) :
    ∃ u k, Live domain v u pc m tag ∧ u 10 = n ∧ u 18 = acc+x.length+xs.flatten.length ∧
      Link.AtPC text domain s k (start+162) u m := by
  induction xs generalizing i x acc fuel w
  all_goals
    obtain ⟨width, len, value, rest⟩ := parts
    have top := live.stack.top
    have fitsSP := live.stack.fits 2
    let t := addLength rv w x.length
    have held : Live domain v t pc m tag := by
      unfold t addLength
      iterate 3 refine Live.set ?_ _ _ (by decide)
      exact live
    have ptr : t 11 = base v+1248+16 * (i+1) := by
      change rv.plus (w 11) 16 = _
      rw [src]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have amount : t 18 = acc+x.length := by
      change rv.plus x.length (w 18) = _
      rw [sum]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+4)
        (if i+1 = n then start+162 else start+158) t m := by
      apply hit.then_segment image (by decide)
      rw [code.sum, src, show rv.plus (base v+1248+16 * i) 0 = base v+1248+16 * i from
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

theorem flags (tag : UInt8) :
    srai (rv.signed 8 tag.toNat) 63 = (if 128 ≤ tag.toNat then 2^64-1 else 0) ∧
    (rv.signedKey (rv.signed 8 tag.toNat) < rv.signedKey 0 ↔ 128 ≤ tag.toNat) :=
  (show ∀ i : Fin 256, srai (rv.signed 8 i.val) 63 = (if 128 ≤ i.val then 2^64-1 else 0) ∧
    (rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ 128 ≤ i.val) by decide +kernel) tag.toFin

private theorem overhead_eq (w : Registers) (tag : UInt8) (cap : n ≤ 64) :
    overhead rv w n tag.toNat 18 = if 128 ≤ tag.toNat then 8*n else 0 := by
  have raw (op : Alu) : overhead op w n tag.toNat 18 =
      op.mask (srai (op.signed 8 tag.toNat) 63) (op.left n 3) := rfl
  rw [raw, (flags tag).1]
  split
  · exact (show ∀ i : Fin 65, rv.mask (2^64-1) (rv.left i.val 3) = 8 * i.val by
      decide +kernel) ⟨n, by omega⟩
  exact (show ∀ i : Fin 65, rv.mask 0 (rv.left i.val 3) = 0 by decide +kernel) ⟨n, by omega⟩

private theorem measureParts (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+149) w m)
    (active : Caller domain v w pc m)
    (read : readLE m 1 (base v+17) = tag.toNat) (parts : Parts domain v m xs) :
    ∃ u k, Live domain v u pc m tag ∧ u 10 = xs.length ∧ u 18 = (combine tag xs).length ∧
      Link.AtPC text domain s k (start+162) u m := by
  have top := active.stack.top
  have fitsSP := active.stack.fits 2
  have mapped := active.stack.mapped
  let y := overhead rv w xs.length tag.toNat
  have startLoop : Link.AtPC text domain s (fuel+6)
      (if xs.length = 0 then start+162 else start+155) y m := by
    apply hit.then_segment image (by decide)
    rw [code.count, active.sp, active.table, show rv.plus (base v+3288) 0 = base v+3288 from
      Nat.mod_eq_of_lt (by omega), show rv.plus (base v) 17 = base v+17 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) parts.count ?_
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) read ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have mode : Live domain v y pc m tag := by
    refine ⟨⟨?_, active.machine, active.dest, active.table⟩, rfl⟩
    unfold y overhead
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have count : y 10 = xs.length := rfl
  have init : y 18 = if 128 ≤ tag.toNat then 8*xs.length else 0 :=
    overhead_eq w tag parts.bound
  have target : (combine tag xs).length = y 18 + xs.flatten.length := by
    rw [combine.length, init]
  rw [target]
  clear target
  cases xs with
  | nil =>
    rw [if_pos (by rfl)] at startLoop
    exact ⟨_, _, mode, count, rfl, startLoop⟩
  | cons x xs =>
    let n := (x::xs).length
    let t := initSum rv y
    have cap : n ≤ 64 := parts.bound
    have size := parts.items.bound
    rw [List.flatten_cons, List.length_append] at size
    rw [if_neg (by simp)] at startLoop
    have go := startLoop.then_tail image (by decide) (code.first rv _)
    have live : Live domain v t pc m tag := by
      unfold t initSum
      iterate 3 refine Live.set ?_ _ _ (by decide)
      exact mode
    have ptr : rv.plus (y 2) 1248 = base v+1248 := by
      rw [mode.sp]; exact Nat.mod_eq_of_lt (by omega)
    have stop : t 12 = base v+1248+16*n := by
      change rv.plus (rv.plus (y 2) 1248) (rv.left (y 10) 4) = _
      rw [ptr, count, shift cap]; exact Nat.mod_eq_of_lt (by omega)
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc]
    exact sumLoop (acc := y 18) code image go live mapped parts.items cap
      (by simp [Nat.add_comm]) (by have := parts.bound; split at init <;> omega)
      count ptr stop rfl

theorem Code.measure (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+149) w m)
    (active : Caller domain v w pc m)
    (read : readLE m 1 (base v+17) = tag.toNat) (parts : Parts domain v m xs) :
    if (combine tag xs).length ≤ 520 then
      ∃ u k, Live domain v u pc m tag ∧ u 10 = xs.length ∧ u 18 = (combine tag xs).length ∧
        Link.AtPC text domain s k (start+164) u m
    else PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨u, _, ready, count, total, next⟩ := measureParts code image hit active read parts
  have check := code.limit rv u
  dsimp only at check
  rw [show put u 11 (rv.plus 0 520) 11 = 520 from rfl,
    show put u 11 (rv.plus 0 520) 18 = _ from total] at check
  split
  · rename_i fits
    rw [if_neg (by omega)] at check
    exact ⟨_, _, ready.set 11 _ (by decide), count, total, next.then_tail image (by decide) check⟩
  rename_i bad
  rw [if_pos (by omega)] at check
  exact code.abort layout image (next.then_tail image (by decide) check) (ready.set 11 _ (by decide))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
