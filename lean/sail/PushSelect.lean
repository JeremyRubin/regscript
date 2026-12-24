import PushFrame
import SourceRingRow

/-! Bank zero must exist, and a push through the ordinary writer
  cannot overwrite when full. Both failures return false but only
  the second occurs after the saved registers hit the stack. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool ptr len n first count arena : Nat}
  {b : ReleaseDirectory.Bank}

structure Select (code : List Insn) (push : Nat) : Prop extends Layout code push where
  number : ∀ op w, runSegment code op 2 push w =
    .read 4 (op.plus (w 10) 1540) fun n =>
      let t := put w 15 (op.signed 32 n)
      if w 11 ≥ t 15 then .tail (address (push+15)) t else .tail (address (push+2)) t
  empty : ∀ op w, runSegment code op 2 (push+15) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  row : ∀ op w, runSegment code op 6 (push+5) w =
    let t := put w 15 (op.left (w 11) 3)
    let t := put t 11 (op.left (w 11) 5)
    let t := put t 11 (op.minus (t 11) (t 15))
    let t := put t 8 (op.plus (t 10) (t 11))
    .read 4 (op.plus (t 8) 12) fun n =>
      let u := put t 15 (op.signed 32 n)
      if u 14 ≠ 0 then .tail (address (push+17)) u else .tail (address (push+11)) u
  capacity : ∀ op w, runSegment code op 2 (push+11) w =
    .read 4 (op.plus (w 8) 4) fun n =>
      let t := put w 11 (op.signed 32 n)
      if t 15 ≠ t 11 then .tail (address (push+17)) t else .tail (address (push+13)) t
  full : ∀ op w, runSegment code op 2 (push+13) w =
    .tail (address (push+79)) (put w 11 (op.plus 0 0))

structure Pool (domain : Nat → Prop) (m : RAM) (pool n : Nat) : Prop where
  room : pool+1592 ≤ 2^64
  mapped : Mapped domain 1592 pool
  count : readLE m 4 (pool+1540) = n
  bound : n ≤ 64

theorem Select.check (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len)
    (memory : Pool domain m pool n) :
    Link.AtPC text domain s (fuel+2) (if n = 0 then push+15 else push+2) (put v 15 n) m := by
  have := memory.room
  have := memory.bound
  apply hit.then_segment image (by decide)
  rw [code.number, args.pointer,
    show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => memory.mapped k (by omega) (by omega)) memory.count ?_
  dsimp only
  rw [show rv.signed 32 n = n from if_pos (by omega)]
  change Link.Reaches _ (if v 11 ≥ n then _ else _) _ _
  simp only [args.id, show (0 ≥ n) = (n = 0) from propext (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Select.absent (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len)
    (memory : Pool domain m pool 0) (fits : v 1 < 2^64) :
    Batch.CallResult text domain s v pc m false := by
  have start := code.check image hit args memory
  simp only [↓reduceIte] at start
  refine ⟨fuel+2+2, _, (Preserved.put_reg v 15 0 rfl).trans
    (.put_reg _ 10 0 rfl), rfl, ?_⟩
  apply start.then_segment image (by decide)
  have ret : jalrTarget (v 1) 0 = address pc := by
    rw [args.link, target_aligned (args.link ▸ fits) (by unfold address origin; omega)]
  rw [code.empty, show put v 15 0 1 = v 1 from rfl, ret, dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

structure Selected (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool ptr len count : Nat) : Prop extends Frame domain v w pc m where
  bankPtr : w 8 = pool
  poolPtr : w 10 = pool
  data : w 12 = ptr
  size : w 13 = len
  countEq : w 15 = count

theorem Select.rowZero (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len)
    (memory : Pool domain m pool n) (live : n ≠ 0) (stack : Stack domain v pc)
    (data : SourceOp.Row domain (saved v m) pool arena b first count) :
    ∃ w, Selected domain v w pc (saved v m) pool ptr len count ∧
      Link.AtPC text domain s (fuel+11) (push+11) w (saved v m) := by
  have start := code.check image hit args memory
  rw [if_neg live] at start
  obtain ⟨frame, ready⟩ := code.save image start stack (.put_reg v 15 n rfl)
  let t := put (put (put (put (put (put (put v 15 n) 2 (base v)) 15 0) 11 0) 11 0) 8 pool) 15 count
  have := data.room
  have := data.countBound
  refine ⟨t, ⟨(((((frame.write 15 0 (by decide)).write 11 0 (by decide)).write 11 0 (by decide)).write 8 pool
    (by decide)).write 15 count (by decide)), rfl, args.pointer, args.data, args.size, rfl⟩, ?_⟩
  apply ready.then_segment image (k := 6) (by decide)
  rw [code.row]
  dsimp only
  rw [show put (put v 15 n) 2 (base v) 11 = 0 from args.id]
  have addr : rv.plus (v 10) 0 = pool := by
    rw [args.pointer]; exact Nat.mod_eq_of_lt (by omega)
  simp [put, show rv.left 0 3 = 0 from rfl, show rv.left 0 5 = 0 from rfl,
    show rv.minus 0 0 = 0 from rfl]
  rw [addr, show rv.plus pool 12 = pool+12 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.countEq ?_
  rw [show rv.signed 32 count = count from if_pos (by omega)]
  rw [if_pos args.overwrite]
  exact Link.Reaches.tail _ _ _ _

theorem Select.available (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len)
    (memory : Pool domain m pool n) (live : n ≠ 0) (stack : Stack domain v pc)
    (data : SourceOp.Row domain (saved v m) pool arena b first count) :
    if count < b.capacity then
      ∃ fuel w, Selected domain v w pc (saved v m) pool ptr len count ∧
        Link.AtPC text domain s fuel (push+17) w (saved v m)
    else Batch.CallResult text domain s v pc (saved v m) false := by
  obtain ⟨w, fields, atRow⟩ := code.rowZero image hit args memory live stack data
  have := data.live
  have := data.room
  have := data.small
  have next : Link.AtPC text domain s (fuel+13)
      (if count ≠ b.capacity then push+17 else push+13) (put w 11 b.capacity) (saved v m) := by
    apply atRow.then_segment image (k := 2) (by decide)
    rw [code.capacity, fields.bankPtr,
      show rv.plus pool 4 = pool+4 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.capacity ?_
    dsimp only
    rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)]
    change Link.Reaches _ (if w 15 ≠ b.capacity then _ else _) _ _
    rw [fields.countEq]
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame := fields.write 11 b.capacity (by decide)
  split
  · rw [if_pos (by omega)] at next
    exact ⟨_, _, ⟨frame, fields.bankPtr, fields.poolPtr, fields.data, fields.size,
      fields.countEq⟩, next⟩
  rw [if_neg (by omega)] at next
  have ret := next.then_tail image (by decide) (code.full rv _)
  exact ⟨_, (frame.write 11 0 (by decide)).finish code.toLayout image ret (ok := false) rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
