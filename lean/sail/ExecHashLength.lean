import ExecHashFrame
import ExecSegmentDescriptors

/-! A successful segment call supplies a count and at most 64 spans.
  The length loop reads only the second word of each span. The 520-byte
  per-span bound prevents wrap before the 1024-byte vector guard. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def initSum (op : Alu) (w : Registers) :=
  let first := op.plus (w 2) 176
  let size := op.left (w 13) 4
  let t := put (put w 10 (op.plus 0 0)) 11 first
  put (put t 12 size) 12 (op.plus first size)

def addLength (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 14 n) 11 (op.plus (w 11) 16)) 10 (op.plus n (w 10))

structure LengthCode (code : List Insn) (start : Nat) : Prop where
  check : ∀ w, runSegment code rv 1 (start+43) w =
    if w 10 ≠ 0 then .tail (address (start+211)) w else .tail (address (start+44)) w
  fail : ∀ w, runSegment code rv 1 (start+44) w = .tail (address (start+353)) w
  count : ∀ op w, runSegment code op 2 (start+211) w =
    .read 8 (op.plus (w 2) 32) fun n =>
      if n = 0 then .tail (address (start+234)) (put w 13 n)
      else .tail (address (start+213)) (put w 13 n)
  first : ∀ op w, runSegment code op 4 (start+213) w =
    .tail (address (start+217)) (initSum op w)
  sum : ∀ op w, runSegment code op 4 (start+217) w =
    .read 8 (op.plus (w 11) 0) fun len =>
      let t := addLength op w len
      if t 11 ≠ t 12 then .tail (address (start+217)) t else .tail (address (start+221)) t
  limit : ∀ op w, runSegment code op 2 (start+221) w =
    let t := put w 11 (op.plus 0 1024)
    if t 11 < t 10 then .tail (address (start+353)) t else .tail (address (start+223)) t
  pass : ∀ w, runSegment code rv 1 (start+223) w = .tail (address (start+235)) w
  empty : ∀ op w, runSegment code op 1 (start+234) w =
    .tail (address (start+235)) (put w 10 (op.plus 0 0))

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w : Registers} {m : RAM} {text : List Nat} {pc start fuel i n acc : Nat}
  {x : Bytes} {xs : List Bytes}

theorem LengthCode.reject (code : LengthCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+43) w m)
    (active : Active domain v w pc m) (failed : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have check := code.check w
  rw [if_neg (show ¬w 10 ≠ 0 from fun ne => ne failed)] at check
  have bad := hit.then_tail image (by decide) check
  exact active.toFrame.abort layout image (bad.then_tail image (by decide) (code.fail _))

private theorem sumLoop (code : LengthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+217) w m)
    (active : Active domain v w pc m)
    (table : SegmentOp.Descriptors domain m (base v+168+16 * i) (x::xs) valid)
    (bound : n ≤ 64) (remaining : i+1+xs.length = n) (size : acc ≤ 520 * i)
    (count : w 13 = n) (src : w 11 = base v+176+16 * i)
    (stop : w 12 = base v+176+16*n) (sum : w 10 = acc) :
    ∃ u k, Active domain v u pc m ∧ u 13 = n ∧ u 10 = acc+x.length+xs.flatten.length ∧
      Link.AtPC text domain s k (start+221) u m := by
  induction xs generalizing i x acc fuel w
  all_goals
    obtain ⟨p, addr, len, borrow, width, safe⟩ := table 0 x rfl
    rw [show base v+168+16 * i+16*0+8 = base v+176+16 * i by omega] at len
    have top := active.stack.top
    have fitsSP := active.stack.fits 2
    let t := addLength rv w x.length
    have held : Active domain v t pc m := by
      unfold t addLength
      iterate 3 refine Active.put ?_ _ _ (by decide)
      exact active
    have ptr : t 11 = base v+176+16*(i+1) := by
      change rv.plus (w 11) 16 = _
      rw [src]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have amount : t 10 = acc+x.length := by
      change rv.plus x.length (w 10) = _
      rw [sum]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+4)
        (if i+1 = n then start+221 else start+217) t m := by
      apply hit.then_segment image (by decide)
      rw [code.sum, src, show rv.plus (base v+176+16 * i) 0 = base v+176+16 * i from
        Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) len ?_
      dsimp only
      rw [show addLength rv w x.length 11 = _ from ptr, show addLength rv w x.length 12 = _ from stop]
      split <;> split <;> first | omega | exact Link.Reaches.tail _ _ _ _
    simp only [List.length_cons, List.length_nil] at remaining
  case nil =>
    rw [if_pos (show i+1 = n by omega)] at next
    exact ⟨t, _, held, count, by simpa using amount, next⟩
  case cons y ys ih =>
    rw [if_neg (show i+1 ≠ n by omega)] at next
    have rest := table.tail
    rw [show base v+168+16 * i+16 = base v+168+16*(i+1) by omega] at rest
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc]
    exact ih next held rest (by omega) (by omega) count ptr stop amount

theorem LengthCode.measure (code : LengthCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+43) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1)
    (count : readLE m 8 (base v+32) = xs.length) (bound : xs.length ≤ 64)
    (table : SegmentOp.Descriptors domain m (base v+168) xs valid) :
    if xs.flatten.length ≤ 1024 then
      ∃ u k, Active domain v u pc m ∧ u 10 = xs.flatten.length ∧ u 13 = xs.length ∧
        Link.AtPC text domain s k (start+235) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have check := code.check w
  rw [if_pos (show w 10 ≠ 0 by omega)] at check
  have read := hit.then_tail image (by decide) check
  have top := active.stack.top
  have fitsSP := active.stack.fits 2
  have first : Link.AtPC text domain s (fuel+1+2)
      (if xs.length = 0 then start+234 else start+213) (put w 13 xs.length) m := by
    apply read.then_segment image (by decide)
    rw [code.count, active.sp, show rv.plus (base v) 32 = base v+32 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) count ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have held := active.put 13 xs.length (by decide)
  cases xs with
  | nil =>
    rw [if_pos (show ([] : List Bytes).length = 0 from rfl)] at first
    rw [if_pos (by decide)]
    exact ⟨_, _, held.put 10 _ (by decide), rfl, rfl,
      first.then_tail image (by decide) (code.empty rv _)⟩
  | cons x xs =>
    let n := (x::xs).length
    let t := initSum rv (put w 13 n)
    have cap : n ≤ 64 := bound
    rw [if_neg (by simp)] at first
    have go := first.then_tail image (by decide) (code.first rv _)
    have live : Active domain v t pc m := by
      unfold t initSum
      iterate 4 refine Active.put ?_ _ _ (by decide)
      exact held
    have ptr : rv.plus (w 2) 176 = base v+176 := by
      rw [active.sp]; exact Nat.mod_eq_of_lt (by omega)
    have shift : rv.left n 4 = 16*n := by
      change (n <<< 4)%2^64 = _
      rw [Nat.shiftLeft_eq]
      omega
    have stop : t 12 = base v+176+16*n := by
      change rv.plus (rv.plus (w 2) 176) (rv.left n 4) = _
      rw [ptr, shift]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨u, _, ready, count, total, next⟩ :=
      sumLoop (i := 0) (acc := 0) code image go live table cap
        (by simp [n, Nat.add_comm]) (by decide) rfl ptr stop rfl
    rw [Nat.zero_add] at total
    rw [List.flatten_cons, List.length_append]
    have test := code.limit rv u
    dsimp only at test
    rw [show put u 11 (rv.plus 0 1024) 11 = 1024 from rfl,
      show put u 11 (rv.plus 0 1024) 10 = _ from total] at test
    have after := ready.put 11 (rv.plus 0 1024) (by decide)
    split
    · rename_i fits
      rw [if_neg (Nat.not_lt.mpr fits)] at test
      have passed := next.then_tail image (by decide) test
      exact ⟨_, _, after, total, count, passed.then_tail image (by decide) (code.pass _)⟩
    rename_i bad
    rw [if_pos (Nat.lt_of_not_ge bad)] at test
    exact after.toFrame.abort layout image (next.then_tail image (by decide) test)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
