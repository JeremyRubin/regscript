import PushLength

/-! After copying the span, deque_push reloads count and capacity.
  A free slot implies the overwrite branch cannot be taken. The
  only descriptor change is the new count. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool count capacity : Nat}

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

structure Counts (domain : Nat → Prop) (m : RAM) (pool count capacity : Nat) : Prop where
  room : pool+24 ≤ 2^64
  mapped : Mapped domain 24 pool
  capacityEq : readLE m 4 (pool+4) = capacity
  countEq : readLE m 4 (pool+12) = count
  free : count < capacity
  bound : capacity ≤ 520000

def increment (m : RAM) (pool count : Nat) := storeLE m 4 (pool+12) (count+1)

theorem CommitCode.run (code : CommitCode (loadLinked text 0) push)
    (layout : Layout (loadLinked text 0) push) (image : Link.Image text)
    (ready : Ready s w (ptr (push+65))) (mem : Covers s m domain)
    (frame : Frame domain v w pc m) (bank : w 8 = pool) (away : v 2 ≤ pool)
    (data : Counts domain m pool count capacity) :
    Batch.CallResult text domain s v pc (increment m pool count) true := by
  have := data.room
  have := data.free
  have := data.bound
  let t := put (put w 10 capacity) 11 count
  have reload : Link.AtPC text domain s 3 (push+68) t m := by
    apply image.segment (by decide) ready mem
    rw [code.reload, bank,
      show rv.plus pool 4 = pool+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
      data.capacityEq (.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_)
    dsimp only
    rw [show rv.signed 32 count = count from if_pos (by omega),
      show rv.signed 32 capacity = capacity from if_pos (by omega)]
    change Link.Reaches _ (if count ≥ capacity then _ else _) _ _
    rw [if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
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
