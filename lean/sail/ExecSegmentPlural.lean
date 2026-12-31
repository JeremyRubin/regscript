import ExecSegmentPluralSuffix

/-! All count and capacity checks precede the first store, so rejected
  selectors leave RAM unchanged. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

private theorem PluralCode.fetchPool (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+7) w m)
    (live : Nested route domain v w pc ret m i n) (tag : w 11 = 127+k)
    (machine : w 10 = v 10) (parts : w 12 = v 12) (cursor : w 13 = route.form.base v+route.form.delta)
    (input : PluralInput domain v m pool lengths arena banks valid) :
    ∃ t, Nested route domain v t pc ret m i n ∧ t 10 = pool ∧ t 11 = 127+k ∧ t 12 = v 12 ∧ t 13 = route.form.base v+route.form.delta ∧
      Link.AtPC text domain s (fuel+1+2) (if banks.length = 0 then start+65 else start+10) t m := by
  have := input.room
  have := input.view.room
  have := input.view.bound
  let r := put w 10 pool
  have current : Nested route domain v r pc ret m i n := live.pluralPut 10 pool rfl
  have entered : Link.AtPC text domain s (fuel+1) (start+8) r m := by
    apply hit.then_segment image (by decide)
    rw [code.pool, machine, show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun d lo hi => input.machine d (by omega) (by omega)) input.view.pointer ?_
    exact Link.Reaches.tail _ _ _ _
  let t := put r 14 banks.length
  refine ⟨t, current.pluralPut _ _ rfl, rfl, tag, parts, cursor, ?_⟩
  apply entered.then_segment image (by decide)
  rw [code.rows, show r 10 = pool from rfl,
    show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun d lo hi => input.view.mapped d (by omega) (by omega)) input.view.count ?_
  dsimp only
  rw [show rv.signed 32 banks.length = banks.length from if_pos (by omega)]
  change Link.Reaches _ (if banks.length = 0 then .tail (address (start+65)) t
    else .tail (address (start+10)) t) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem PluralCode.nonempty (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+10) w m)
    (live : Nested route domain v w pc ret m i n) (ptr : w 10 = pool) (tag : w 11 = 127+k)
    (parts : w 12 = v 12) (cursor : w 13 = route.form.base v+route.form.delta)
    (pos : 0 < k) (bound : k ≤ 64) (small : n ≤ 64)
    (input : PluralInput domain v m pool lengths arena (bank::banks) valid) :
    if k ≤ bank.values.length ∧ n+k ≤ 64 then
      PluralSuccess route text domain s v pc ret start m i n pool k bank valid
    else PluralRejected route text domain s v pc ret start i n m := by
  let t := put (put (put (put w 14 n) 11 k) 14 (n+k)) 15 (rv.plus 0 64)
  have current : Nested route domain v t pc ret m i n := by
    unfold t
    iterate 4 refine Nested.pluralPut ?_ _ _ rfl
    exact live
  have capacity : Link.AtPC text domain s (fuel+5)
      (if 64 < n+k then start+65 else start+15) t m := by
    have := live.stack.room
    have := live.stack.top route.form
    have := route.form.bounds
    have := live.stack.fits 2
    apply hit.then_segment image (by decide)
    rw [code.limit, cursor, show rv.plus (route.form.base v+route.form.delta) 0 = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun d lo hi => live.stack.mapped d (by omega) (by omega)) live.total ?_
    dsimp only
    rw [tag, show rv.plus (127+k) (2^64-127) = k by simp only [rv, add]; omega,
      show rv.plus n k = n+k from Nat.mod_eq_of_lt (by omega)]
    change Link.Reaches _ (if 64 < n+k then .tail (address (start+65)) t
      else .tail (address (start+15)) t) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases large : 64 < n+k
  · rw [if_pos large] at capacity
    rw [if_neg (by omega)]
    exact ⟨_, t, current, capacity⟩
  rw [if_neg large] at capacity
  obtain ⟨b, first, row⟩ := input.head bank rfl
  let u := put t 14 bank.values.length
  have next : Nested route domain v u pc ret m i n := current.pluralPut _ _ rfl
  have compare : Link.AtPC text domain s (fuel+5+2)
      (if bank.values.length < k then start+65 else start+17) u m := by
    have := row.data.room
    have := row.data.countBound
    apply capacity.then_segment image (by decide)
    rw [code.available, show t 10 = pool from ptr,
      show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun d lo hi => row.data.mapped d (by omega) (by omega)) row.data.countEq ?_
    dsimp only
    rw [show t 11 = k from rfl,
      show rv.signed 32 bank.values.length = bank.values.length from if_pos (by omega)]
    change Link.Reaches _ (if bank.values.length < k then .tail (address (start+65)) u
      else .tail (address (start+17)) u) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases short : bank.values.length < k
  · rw [if_pos short] at compare
    rw [if_neg (by omega)]
    exact ⟨_, u, next, compare⟩
  rw [if_neg short] at compare
  rw [if_pos (by omega)]
  exact code.suffix image compare next input row ptr rfl parts cursor rfl pos (by omega) (by omega)

theorem PluralCode.run (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+7) w m)
    (live : Nested route domain v w pc ret m i n) (tag : w 11 = sel.toNat)
    (machine : w 10 = v 10) (parts : w 12 = v 12) (cursor : w 13 = route.form.base v+route.form.delta)
    (plural : 128 ≤ sel.toNat ∧ sel.toNat < 192) (small : n ≤ 64)
    (input : PluralInput domain v m pool lengths arena banks valid) :
    let k := sel.toNat-127
    match banks with
    | [] => PluralRejected route text domain s v pc ret start i n m
    | bank::_ =>
      if k ≤ bank.values.length ∧ n+k ≤ 64 then
        PluralSuccess route text domain s v pc ret start m i n pool k bank valid
      else PluralRejected route text domain s v pc ret start i n m := by
  intro k
  have pos : 0 < k := by unfold k; omega
  have bound : k ≤ 64 := by unfold k; omega
  have tag' : w 11 = 127+k := by unfold k; omega
  obtain ⟨t, current, ptr, selEq, buf, dest, entered⟩ := code.fetchPool image hit live tag' machine parts cursor input
  cases banks with
  | nil =>
    rw [if_pos (by rfl)] at entered
    exact ⟨_, t, current, entered⟩
  | cons bank rest =>
    rw [if_neg (by simp)] at entered
    exact code.nonempty image entered current ptr selEq buf dest pos bound small input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
