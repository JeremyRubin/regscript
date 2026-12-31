import ExecReductionL1Tail

/-! At a group boundary the right cursor is the start pointer plus
    the stride times the number of completed groups. This is also
    the address used by the compiler to compute the inner stop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel acc i : Nat} {xs ys : List UInt8}

structure GroupState (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (xs ys : List UInt8) (acc i : Nat) : Prop extends Writer domain v w pc m where
  left : SourceOp.Borrow domain m (w 18) xs
  right : Input domain m (w 10) (w 13) ys
  length : w 20 = xs.length
  size : ys.length = xs.length
  total : w 12 = acc
  bound : acc ≤ i*255
  small : i+xs.length ≤ 520
  index : w 11 ≤ i
  addressEq : w 10 = w 21+w 13*w 11
  last : w 14 = 15

def sum16 (xs ys : List UInt8) (acc : Nat) :=
  ((xs.take 16).zip (ys.take 16)).foldl (ReleaseReduction.step .l1) acc

private theorem one (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+85) w m)
    (cur : GroupState domain v w pc m xs ys acc i) (room : 16 ≤ xs.length) :
    ∃ u n, Kept true (group rv w) u ∧ u 12 = sum16 xs ys acc ∧
      Link.AtPC text domain s n (start+100) u m := by
  have size := cur.size
  have left := cur.left.take 16
  obtain ⟨right, _, _⟩ := cur.right.split (by omega)
  have len : (xs.take 16).length = 16 := by simp [List.length_take, room]
  have other : (ys.take 16).length = 16 := by simp [List.length_take, size, room]
  have a := left.room
  have b := right.room
  rw [len] at a
  rw [other] at b
  have addr := cur.addressEq
  have mul : rv.mul (w 13) (w 11) = w 13*w 11 := Nat.mod_eq_of_lt (by omega)
  have sum : rv.plus (rv.mul (w 13) (w 11)) (w 21) = w 10 := by
    rw [mul]
    change (w 13*w 11+w 21)%2^64 = _
    omega
  let t := group rv w
  have reg (op : Alu) : group op w 16 = op.plus (w 18) 0 ∧
      group op w 17 = op.plus (w 10) 0 ∧
      group op w 15 = op.plus (op.plus (op.mul (w 13) (w 11)) (w 21)) 16 :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨x,y,z⟩ := reg rv
  rw [sum] at z
  have first : t 16 = w 18 := x.trans (Nat.mod_eq_of_lt (by omega))
  have second : t 17 = w 10 := y.trans (Nat.mod_eq_of_lt (by omega))
  have stop : t 15 = t 17+(ys.take 16).length := by
    rw [second, other]
    exact z.trans (Nat.mod_eq_of_lt b)
  have init := hit.then_tail image (by decide) (code.beginGroup rv w)
  have := cur.small
  exact code.bytes (full := true) (w := t) (xs := xs.take 16) (ys := ys.take 16)
    image init (by change SourceOp.Borrow _ _ (t 16) _; rwa [first])
    (by change SourceOp.Borrow _ _ (t 17) _; rwa [second]) stop
    (List.length_pos_iff.mp (by omega)) (by omega) cur.total cur.bound (by omega)

private theorem advanceState (cur : GroupState domain v w pc m xs ys acc i)
    (room : 16 ≤ xs.length) (kept : Kept true (group rv w) t)
    (result : t 12 = sum16 xs ys acc) :
    GroupState domain v (nextGroup rv t) pc m (xs.drop 16) (ys.drop 16)
      (sum16 xs ys acc) (i+16) := by
  have stable : Writer domain v (group rv w) pc m := by
    refine ⟨?_, cur.machine, cur.dest⟩
    unfold group
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact cur.toFrame
  have live := kept.writer stable
  have held : Writer domain v (nextGroup rv t) pc m := by
    refine ⟨?_, live.machine, live.dest⟩
    unfold nextGroup
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have size := cur.size
  have small := cur.small
  have idx := cur.index
  have addr := cur.addressEq
  obtain ⟨_, right, safe⟩ := cur.right.split (by omega)
  have left := cur.left.drop room
  have roomLeft := cur.left.room
  have regs (op : Alu) :
      let u := nextGroup op t
      u 18 = op.plus (w 18) 16 ∧ u 10 = op.plus (w 10) (w 13) ∧
      u 20 = op.plus xs.length (2^64-16) ∧ u 11 = op.plus (w 11) 1 := by
    change op.plus (t 18) 16 = _ ∧ op.plus (t 10) (t 13) = _ ∧
      op.plus (t 20) (2^64-16) = _ ∧ op.plus (t 11) 1 = _
    rw [kept 18 (by decide), kept 10 (by decide), kept 13 (by decide),
      kept 20 (by decide), kept 11 (by decide), ← cur.length]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a,b,c,d⟩ := regs rv
  have x : nextGroup rv t 18 = w 18+16 := a.trans (Nat.mod_eq_of_lt (by omega))
  have y : nextGroup rv t 10 = w 10+w 13 := b.trans (Nat.mod_eq_of_lt safe)
  have n : nextGroup rv t 11 = w 11+1 := d.trans (Nat.mod_eq_of_lt (by omega))
  have stride : nextGroup rv t 13 = w 13 := kept 13 (by decide)
  have basePtr : nextGroup rv t 21 = w 21 := kept 21 (by decide)
  refine ⟨held, by rwa [x], by rwa [y, stride], ?_, ?_, result, ?_, ?_, ?_, ?_,
    (kept 14 (by decide)).trans cur.last⟩
  · rw [c, List.length_drop]
    change (xs.length+(2^64-16))%2^64 = _
    omega
  · simp [size]
  · have limit := fold_bound .l1 ((xs.take 16).zip (ys.take 16)) i acc cur.bound
    simp only [List.length_zip, List.length_take, size, Nat.min_eq_left room, Nat.min_self] at limit
    exact limit
  · rw [List.length_drop]; omega
  · omega
  rw [y, n, stride, basePtr, Nat.mul_succ, addr, Nat.add_assoc]

theorem L1Code.groupStep (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+85) w m)
    (cur : GroupState domain v w pc m xs ys acc i) (room : 16 ≤ xs.length) :
    ∃ u n, GroupState domain v u pc m (xs.drop 16) (ys.drop 16) (sum16 xs ys acc) (i+16) ∧
      Link.AtPC text domain s n (start + (if 16 ≤ (xs.drop 16).length then 85 else 586)) u m := by
  obtain ⟨t, _, kept, result, back⟩ := one code image hit cur room
  have state := advanceState cur room kept result
  have last : t 14 = 15 := (kept 14 (by decide)).trans cur.last
  have more := code.more rv t
  dsimp only at more
  rw [last, state.length] at more
  split
  · rename_i enough
    rw [if_pos (by omega)] at more
    exact ⟨_, _, state, back.then_tail image (by decide) more⟩
  rename_i short
  rw [if_neg (by omega)] at more
  exact ⟨_, _, state, (back.then_tail image (by decide) more).then_tail image
    (by decide) (code.done _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
