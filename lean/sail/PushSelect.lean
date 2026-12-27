import PushFrame
import SourceRingRow
import BatchInvokeGuard

/-! Check the bank id before spilling registers. An overwriting WRITE
  skips the full-bank rejection shared by PUSH and ordinary writes. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool ptr len n first count arena id : Nat} {replace : Bool}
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
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len id replace)
    (memory : Pool domain m pool n) :
    Link.AtPC text domain s (fuel+2) (if id ≥ n then push+15 else push+2) (put v 15 n) m := by
  have := memory.room
  have := memory.bound
  apply hit.then_segment image (by decide)
  rw [code.number, args.pointer,
    show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => memory.mapped k (by omega) (by omega)) memory.count ?_
  dsimp only
  rw [show rv.signed 32 n = n from if_pos (by omega)]
  change Link.Reaches _ (if v 11 ≥ n then _ else _) _ _
  rw [args.id]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Select.absent (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len id replace)
    (memory : Pool domain m pool 0) (fits : v 1 < 2^64) :
    Batch.CallResult text domain s v pc m false := by
  have start := code.check image hit args memory
  rw [if_pos (Nat.zero_le id)] at start
  refine ⟨fuel+2+2, _, (Preserved.put_reg v 15 0 rfl).trans
    (.put_reg _ 10 0 rfl), rfl, ?_⟩
  apply start.then_segment image (by decide)
  have ret : jalrTarget (v 1) 0 = address pc := by
    rw [args.link, target_aligned (args.link ▸ fits) (by unfold address origin; omega)]
  rw [code.empty, show put v 15 0 1 = v 1 from rfl, ret, dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

structure Selected (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool row ptr len count : Nat) : Prop extends Frame domain v w pc m where
  bankPtr : w 8 = row
  poolPtr : w 10 = pool
  data : w 12 = ptr
  size : w 13 = len
  countEq : w 15 = count

theorem Select.readRow (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len id replace)
    (memory : Pool domain m pool n) (live : id < n) (stack : Stack domain v pc)
    (data : SourceOp.Row domain (saved v m) (pool+24 * id) arena b first count) :
    ∃ w, Selected domain v w pc (saved v m) pool (pool+24 * id) ptr len count ∧
      Link.AtPC text domain s (fuel+11) (if replace then push+17 else push+11) w (saved v m) := by
  have start := code.check image hit args memory
  rw [if_neg (by omega)] at start
  obtain ⟨frame, ready⟩ := code.save image start stack (.put_reg v 15 n rfl)
  let x := rv.left id 3
  let y := rv.left id 5
  let z := rv.minus y x
  let t := put (put (put (put (put (put (put v 15 n) 2 (base v)) 15 x) 11 y) 11 z) 8
    (pool+24 * id)) 15 count
  have := data.room
  have := data.countBound
  have addr := SourceOp.rowOffset (Nat.lt_of_lt_of_le live memory.bound) memory.room
  refine ⟨t, ⟨(((((frame.write 15 x (by decide)).write 11 y (by decide)).write 11 z
    (by decide)).write 8 (pool+24 * id) (by decide)).write 15 count (by decide)),
    rfl, args.pointer, args.data, args.size, rfl⟩, ?_⟩
  apply ready.then_segment image (k := 6) (by decide)
  rw [code.row]
  simp [put, args.id, args.pointer, addr,
    show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.countEq ?_
  rw [show rv.signed 32 count = count from if_pos (by omega)]
  rw [args.overwrite]
  cases replace <;> exact Link.Reaches.tail _ _ _ _

theorem Select.available (code : Select (loadLinked text 0) push) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel push v m) (args : Args v pc pool ptr len id replace)
    (memory : Pool domain m pool n) (live : id < n) (stack : Stack domain v pc)
    (data : SourceOp.Row domain (saved v m) (pool+24 * id) arena b first count) :
    if replace = true ∨ count < b.capacity then
      ∃ fuel w, Selected domain v w pc (saved v m) pool (pool+24 * id) ptr len count ∧
        Link.AtPC text domain s fuel (push+17) w (saved v m)
    else Batch.CallResult text domain s v pc (saved v m) false := by
  obtain ⟨w, fields, atRow⟩ := code.readRow image hit args memory live stack data
  by_cases overwrite : replace = true
  · rw [if_pos overwrite] at atRow
    rw [if_pos (Or.inl overwrite)]
    exact ⟨_, w, fields, atRow⟩
  rw [if_neg overwrite] at atRow
  have := data.live
  have := data.room
  have := data.small
  have next : Link.AtPC text domain s (fuel+13)
      (if count ≠ b.capacity then push+17 else push+13) (put w 11 b.capacity) (saved v m) := by
    apply atRow.then_segment image (k := 2) (by decide)
    rw [code.capacity, fields.bankPtr,
      show rv.plus (pool+24 * id) 4 = pool+24 * id+4 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.capacity ?_
    dsimp only
    rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)]
    change Link.Reaches _ (if w 15 ≠ b.capacity then _ else _) _ _
    rw [fields.countEq]
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame := fields.write 11 b.capacity (by decide)
  by_cases free : count < b.capacity
  · rw [if_pos (Or.inr free)]
    rw [if_pos (by omega)] at next
    exact ⟨_, _, ⟨frame, fields.bankPtr, fields.poolPtr, fields.data, fields.size,
      fields.countEq⟩, next⟩
  rw [if_neg (fun h => h.elim overwrite free)]
  rw [if_neg (by omega)] at next
  have ret := next.then_tail image (by decide) (code.full rv _)
  exact ⟨_, (frame.write 11 0 (by decide)).finish code.toLayout image ret (ok := false) rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
