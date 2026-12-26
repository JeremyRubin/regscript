import ExecHashChainFeeCode

/-! The CHAIN loop sums the lengths in the prefix table. Two slots
  must remain available for the counter and current node. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w : Registers} {m : RAM} {text : List Nat} {pc start fuel i n acc first : Nat}
  {x : Bytes} {xs : List Bytes} {packed : UInt8}

private theorem ChainFeeCode.sumLoop (code : ChainFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+158) w m)
    (active : Active domain v w pc m)
    (table : SegmentOp.Descriptors domain m (base v+184+16 * i) (x::xs) valid)
    (bound : n ≤ 64) (remaining : i+1+xs.length = n) (size : acc ≤ 520 * i)
    (count : w 12 = n) (src : w 13 = base v+192+16 * i)
    (stop : w 14 = base v+192+16*n) (sum : w 11 = acc) :
    ∃ u k, Active domain v u pc m ∧ u 10 = w 10 ∧ u 19 = w 19 ∧ u 12 = n ∧
      u 11 = acc+x.length+xs.flatten.length ∧ acc+x.length+xs.flatten.length ≤ 520*n ∧
      Link.AtPC text domain s k (start+162) u m := by
  induction xs generalizing i x acc fuel w
  all_goals
    obtain ⟨p, addr, len, borrow, width, safe⟩ := table 0 x rfl
    rw [show base v+184+16 * i+16*0+8 = base v+192+16 * i by omega] at len
    have top := active.stack.top
    have fitsSP := active.stack.fits 2
    let t := chainAdd rv w x.length
    have held : Active domain v t pc m := by
      unfold t chainAdd
      iterate 3 refine Active.put ?_ _ _ (by decide)
      exact active
    have ptr : t 13 = base v+192+16*(i+1) := by
      change rv.plus (w 13) 16 = _
      rw [src]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have amount : t 11 = acc+x.length := by
      change rv.plus x.length (w 11) = _
      rw [sum]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+4)
        (if i+1 = n then start+162 else start+158) t m := by
      apply hit.then_segment image (by decide)
      rw [code.sum, src, show rv.plus (base v+192+16 * i) 0 = base v+192+16 * i from
        Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) len ?_
      dsimp only
      rw [show chainAdd rv w x.length 13 = _ from ptr, show w 14 = _ from stop]
      split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _
    simp only [List.length_cons, List.length_nil] at remaining
  case nil =>
    rw [if_pos (show i+1 = n by omega)] at next
    exact ⟨t, _, held, rfl, rfl, count, by simpa using amount,
      by simp; omega, next⟩
  case cons y ys ih =>
    rw [if_neg (show i+1 ≠ n by omega)] at next
    have rest := table.tail
    rw [show base v+184+16 * i+16 = base v+184+16*(i+1) by omega] at rest
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc]
    exact ih (w := t) next held rest (by omega) (by omega) count ptr stop amount

theorem ChainFeeCode.measure (code : ChainFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+150) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1)
    (count : readLE m 8 (base v+136) = xs.length) (bound : xs.length ≤ 64)
    (table : SegmentOp.Descriptors domain m (base v+184) xs valid)
    (field : readLE m 1 (base v+104) = packed.toNat) (index : w 19 = first) :
    if xs.length ≤ 62 then
      ∃ u k, Active domain v u pc m ∧ u 10 = packed.toNat ∧ u 19 = first ∧
        u 12 = xs.length ∧ u 11 = xs.flatten.length ∧ xs.flatten.length ≤ 520*xs.length ∧
        Link.AtPC text domain s k (start+164) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have read := code.check.pass image hit ok
  have top := active.stack.top
  have fitsSP := active.stack.fits 2
  let r := put (put (put w 12 xs.length) 10 packed.toNat) 11 0
  have held : Active domain v r pc m := by
    unfold r
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact active
  have firstStep : Link.AtPC text domain s (fuel+1+4)
      (if xs.length = 0 then start+164 else start+155) r m := by
    apply read.then_segment image (by decide)
    rw [code.count, active.sp, show rv.plus (base v) 136 = base v+136 from
      Nat.mod_eq_of_lt (by omega), show rv.plus (base v) 104 = base v+104 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) count ?_
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) field ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  cases xs with
  | nil =>
    rw [if_pos (show ([] : List Bytes).length = 0 from rfl)] at firstStep
    rw [if_pos (by decide)]
    exact ⟨r, _, held, rfl, index, rfl, rfl, by decide, firstStep⟩
  | cons x xs =>
    let n := (x::xs).length
    let t := chainInit rv r
    have cap : n ≤ 64 := bound
    rw [if_neg (by simp)] at firstStep
    have go := firstStep.then_tail image (by decide) (code.first rv _)
    have live : Active domain v t pc m := by
      unfold t chainInit
      iterate 3 refine Active.put ?_ _ _ (by decide)
      exact held
    have ptr : rv.plus (r 2) 192 = base v+192 := by
      rw [held.sp]; exact Nat.mod_eq_of_lt (by omega)
    have shift : rv.left n 4 = 16*n := by
      change (n <<< 4)%2^64 = _
      rw [Nat.shiftLeft_eq]
      omega
    have endPtr : t 14 = base v+192+16*n := by
      change rv.plus (rv.plus (r 2) 192) (rv.left n 4) = _
      rw [ptr, shift]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨u, _, ready, header, firstEq, actual, total, room, next⟩ :=
      code.sumLoop (i := 0) (acc := 0) image go live table cap
        (by simp [n, Nat.add_comm]) (by decide) rfl ptr endPtr rfl
    rw [Nat.zero_add] at total room
    rw [List.flatten_cons, List.length_append]
    have test := code.limit rv u
    dsimp only at test
    rw [show put u 13 (rv.plus 0 62) 13 = 62 from rfl, actual] at test
    have after := ready.put 13 (rv.plus 0 62) (by decide)
    split
    · rename_i fits
      rw [if_neg (Nat.not_lt.mpr fits)] at test
      exact ⟨_, _, after, header, firstEq.trans index, actual, total, room,
        next.then_tail image (by decide) test⟩
    rename_i bad
    rw [if_pos (Nat.lt_of_not_ge bad)] at test
    exact after.toFrame.abort layout image (next.then_tail image (by decide) test)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
