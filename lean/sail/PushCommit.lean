import PushLength

/-! After the copy, a free slot increases the count. A full bank
  advances its front and leaves the count unchanged. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool count first arena : Nat} {b : ReleaseDirectory.Bank}

structure CommitCode (code : List Insn) (push : Nat) : Prop where
  reload : ∀ op w, runSegment code op 3 (push+65) w =
    .read 4 (op.plus (w 8) 4) fun capacity =>
    .read 4 (op.plus (w 8) 12) fun count =>
      let t := put (put w 10 (op.signed 32 capacity)) 11 (op.signed 32 count)
      if t 11 ≥ t 10 then .tail (address (push+71)) t else .tail (address (push+68)) t
  update : ∀ op w, runSegment code op 4 (push+68) w =
    let t := put w 11 (op.plus (w 11) 1)
    .write 4 (op.plus (w 8) 12) (op.low (t 11))
      (.tail (address (push+79)) (put t 11 (op.plus 0 1)))
  advance : ∀ op w, runSegment code op 8 (push+71) w =
    .read 4 (op.plus (w 8) 8) fun first =>
      let t := put w 11 (op.signed 32 first)
      let t := put t 11 (op.addWord (t 11) 1)
      let t := put t 12 (op.ltU (t 11) (t 10))
      let t := put t 12 (op.plus (t 12) (2^64-1))
      let t := put t 10 (op.mask (t 12) (t 10))
      let t := put t 11 (op.subWord (t 11) (t 10))
      .write 4 (op.plus (t 8) 8) (op.low (t 11))
        (.tail (address (push+79)) (put t 11 (op.plus 0 1)))

def increment (m : RAM) (pool count : Nat) := storeLE m 4 (pool+12) (count+1)

def commitRow (m : RAM) (row first count capacity : Nat) :=
  if count < capacity then increment m row count
  else storeLE m 4 (row+8) (Deque.index first 1 capacity)

private theorem CommitCode.advanceRow (code : CommitCode (loadLinked text 0) push)
    (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s 3 (push+71) w m)
    (frame : Frame domain v w pc m) (bank : w 8 = pool) (away : v 2 ≤ pool)
    (data : SourceOp.Row domain m pool arena b first count) (cap : w 10 = b.capacity) :
    Batch.CallResult text domain s v pc (storeLE m 4 (pool+8) (Deque.index first 1 b.capacity)) true := by
  let x := Deque.index first 1 b.capacity
  let y := rv.plus (rv.ltU (rv.addWord (rv.signed 32 first) 1) b.capacity) (2^64-1)
  let u := put (put (put (put (put (put (put w 11 (rv.signed 32 first)) 11
    (rv.addWord (rv.signed 32 first) 1)) 12 (rv.ltU (rv.addWord (rv.signed 32 first) 1)
    b.capacity)) 12 y) 10 (rv.mask y b.capacity)) 11 x) 11 1
  have := data.room
  have := data.small
  have := data.cursor
  have index : rv.subWord (rv.addWord (rv.signed 32 first) 1) (rv.mask y b.capacity) = x := by
    have eq := SourceOp.wrapped.index data.cursor (show 1 ≤ b.capacity by omega) data.small
    rw [SourceOp.wrapped, show rv.signed 32 b.capacity = b.capacity from if_pos (by omega),
      show rv.addWord 1 (rv.signed 32 first) = rv.addWord (rv.signed 32 first) 1 by
        simp only [rv, addw, Nat.add_comm 1]] at eq
    exact eq
  have bound : x < b.capacity := Deque.index_lt data.cursor (by omega)
  have done : Link.AtPC text domain s 11 (push+79) u (storeLE m 4 (pool+8) x) := by
    apply hit.then_segment image (k := 8) (by decide)
    rw [code.advance, bank, show rv.plus pool 8 = pool+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.start ?_
    simp [put, bank, cap, show rv.plus pool 8 = pool+8 from Nat.mod_eq_of_lt (by omega)]
    rw [index]
    exact Link.Reaches.store (show rv.low x = x from Nat.mod_eq_of_lt (by omega)) (.tail _ _ _ _)
  have keep : Preserved w u := by
    unfold u
    iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have active : Frame domain v u pc (storeLE m 4 (pool+8) x) :=
    frame.keep keep fun i lo hi => store_outside _ _ _ _ _ (by omega)
  exact ⟨_, active.finish layout image done (ok := true) rfl⟩

theorem CommitCode.run (code : CommitCode (loadLinked text 0) push)
    (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (ready : Ready s w (ptr (push+65))) (mem : Covers s m domain)
    (frame : Frame domain v w pc m) (bank : w 8 = pool) (away : v 2 ≤ pool)
    (data : SourceOp.Row domain m pool arena b first count) :
    Batch.CallResult text domain s v pc (commitRow m pool first count b.capacity) true := by
  have := data.room
  have := data.live
  have := data.small
  let capacity := b.capacity
  have bound : capacity ≤ 520000 := data.small
  have live : count ≤ capacity := data.live
  let t := put (put w 10 capacity) 11 count
  have reload : Link.AtPC text domain s 3 (if count ≥ capacity then push+71 else push+68) t m := by
    apply image.segment (by decide) ready mem
    rw [code.reload, bank,
      show rv.plus pool 4 = pool+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
      data.capacity (.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_)
    dsimp only
    rw [show rv.signed 32 count = count from if_pos (by omega),
      show rv.signed 32 capacity = capacity from if_pos (by omega)]
    change Link.Reaches _ (if count ≥ capacity then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [commitRow]
  split
  case isFalse full =>
    rw [if_pos (Nat.le_of_not_gt full)] at reload
    exact code.advanceRow layout image reload
      ((frame.write 10 capacity (by decide)).write 11 count (by decide)) bank away data rfl
  rw [if_neg (by omega)] at reload
  let u := put (put t 11 (count+1)) 11 1
  have done : Link.AtPC text domain s 7 (push+79) u (increment m pool count) := by
    apply reload.then_segment image (k := 4) (by decide)
    rw [code.update, show t 11 = count from rfl, show t 8 = pool from bank,
      show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega),
      show rv.plus count 1 = count+1 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (show rv.low (count+1) = count+1 from Nat.mod_eq_of_lt (by omega))
      (.tail _ _ _ _)
  have keep : Preserved w u := by
    unfold u t
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have active : Frame domain v u pc (increment m pool count) :=
    frame.keep keep fun i lo hi => store_outside _ _ _ _ _ (by omega)
  exact ⟨_, active.finish layout image done (ok := true) rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
