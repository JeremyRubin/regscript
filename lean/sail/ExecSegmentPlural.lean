import ExecSegmentPluralSuffix

/-! Only the release deque pointer is nonzero. All count and capacity
  checks precede the first store, so rejected selectors leave RAM unchanged. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

private theorem PluralCode.fetchPool (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+72) w m)
    (live : Live domain v w pc m i n) (tag : w 11 = 127+k) (pos : 0 < k) (bound : k ≤ 64)
    (input : PluralInput domain v m pool lengths arena banks valid) :
    ∃ t, Live domain v t pc m i n ∧ t 10 = pool ∧ t 11 = 127+k ∧ t 24 = k ∧
      Link.AtPC text domain s (fuel+3+2) (if banks.length = 0 then start+23 else start+77) t m := by
  have := input.room
  have := input.view.room
  have := input.view.bound
  let r := put (put w 10 pool) 24 k
  have current : Live domain v r pc m i n := (live.pluralPut 10 pool rfl).pluralAmount k
  have entered : Link.AtPC text domain s (fuel+3) (start+75) r m := by
    apply hit.then_segment image (by decide)
    rw [code.pool, live.machine, show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun d lo hi => input.machine d (by omega) (by omega)) input.view.pointer ?_
    dsimp only
    rw [if_neg input.nonzero, tag, show rv.plus (127+k) (2^64-127) = k by
      simp only [rv, add]; omega]
    exact Link.Reaches.tail _ _ _ _
  let t := put r 12 banks.length
  refine ⟨t, current.pluralPut _ _ rfl, rfl, tag, rfl, ?_⟩
  apply entered.then_segment image (by decide)
  rw [code.rows, show r 10 = pool from rfl,
    show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun d lo hi => input.view.mapped d (by omega) (by omega)) input.view.count ?_
  dsimp only
  rw [show rv.signed 32 banks.length = banks.length from if_pos (by omega)]
  change Link.Reaches _ (if banks.length = 0 then .tail (address (start+23)) t
    else .tail (address (start+77)) t) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem PluralCode.nonempty (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+77) w m)
    (live : Live domain v w pc m i n) (ptr : w 10 = pool) (tag : w 11 = 127+k)
    (amt : w 24 = k) (pos : 0 < k) (bound : k ≤ 64) (small : n ≤ 64)
    (input : PluralInput domain v m pool lengths arena (bank::banks) valid) :
    if k ≤ bank.values.length ∧ n+k ≤ 64 then
      PluralSuccess text domain s v pc start m i n pool k bank valid
    else PluralRejected text domain s v pc start m := by
  let t := put w 12 (n+k)
  have current : Live domain v t pc m i n := live.pluralPut _ _ rfl
  have capacity : Link.AtPC text domain s (fuel+2)
      (if 64 < n+k then start+23 else start+79) t m := by
    apply hit.then_segment image (by decide)
    rw [code.limit]
    dsimp only
    rw [live.total, amt, live.limit, show rv.plus n k = n+k from Nat.mod_eq_of_lt (by omega)]
    change Link.Reaches _ (if 64 < n+k then .tail (address (start+23)) t
      else .tail (address (start+79)) t) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases large : 64 < n+k
  · rw [if_pos large] at capacity
    rw [if_neg (by omega)]
    exact ⟨_, t, current.toFrame, capacity⟩
  rw [if_neg large] at capacity
  obtain ⟨b, first, row⟩ := input.head bank rfl
  let u := put t 16 bank.values.length
  have next : Live domain v u pc m i n := current.pluralPut _ _ rfl
  have compare : Link.AtPC text domain s (fuel+2+2)
      (if bank.values.length < k then start+23 else start+81) u m := by
    have := row.data.room
    have := row.data.countBound
    apply capacity.then_segment image (by decide)
    rw [code.available, show t 10 = pool from ptr,
      show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun d lo hi => row.data.mapped d (by omega) (by omega)) row.data.countEq ?_
    dsimp only
    rw [show t 24 = k from amt,
      show rv.signed 32 bank.values.length = bank.values.length from if_pos (by omega)]
    change Link.Reaches _ (if bank.values.length < k then .tail (address (start+23)) u
      else .tail (address (start+81)) u) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases short : bank.values.length < k
  · rw [if_pos short] at compare
    rw [if_neg (by omega)]
    exact ⟨_, u, next.toFrame, compare⟩
  rw [if_neg short] at compare
  rw [if_pos (by omega)]
  exact code.suffix image compare next input row ptr tag amt rfl pos (by omega) (by omega)

theorem PluralCode.run (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+72) w m)
    (live : Live domain v w pc m i n) (tag : w 11 = sel.toNat)
    (plural : 128 ≤ sel.toNat ∧ sel.toNat < 192) (small : n ≤ 64)
    (input : PluralInput domain v m pool lengths arena banks valid) :
    let k := sel.toNat-127
    match banks with
    | [] => PluralRejected text domain s v pc start m
    | bank::_ =>
      if k ≤ bank.values.length ∧ n+k ≤ 64 then
        PluralSuccess text domain s v pc start m i n pool k bank valid
      else PluralRejected text domain s v pc start m := by
  intro k
  have pos : 0 < k := by unfold k; omega
  have bound : k ≤ 64 := by unfold k; omega
  have tag' : w 11 = 127+k := by unfold k; omega
  obtain ⟨t, current, ptr, selEq, amt, entered⟩ := code.fetchPool image hit live tag' pos bound input
  cases banks with
  | nil =>
    rw [if_pos (by rfl)] at entered
    exact ⟨_, t, current.toFrame, entered⟩
  | cons bank rest =>
    rw [if_neg (by simp)] at entered
    exact code.nonempty image entered current ptr selEq amt pos bound small input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
