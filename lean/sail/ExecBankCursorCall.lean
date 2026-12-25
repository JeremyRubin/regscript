import ExecBankCursorReturn

/-! Call rs_cursor with the bound bank and the two checked ULEB32
  words. Return to the correct instruction on either outcome. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word cursor pc fuel p len id op pool selector n : Nat}
  {bs tail rest : Bytes}
variable {prev size table count : Nat}

structure Request (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool selector table size id prev count : Nat) : Prop where
  above : v 2 ≤ pool
  room : 64 ≤ BankOp.base v
  stack : Mapped domain 64 (BankOp.base v-64)
  space : Space domain (BankOp.base v) pool (BankOp.base v+32) (BankOp.base v+8)
    (Cursor.position table selector)
  machine : v 10+360 ≤ 2^64
  mapped : Mapped domain 8 (v 10+352)
  deques : readLE m 8 (v 10+352) = pool
  valid : selector ≠ 0 ∧ selector ≤ 2*size
  small : size ≤ 255
  cursorCount : readLE m 4 (pool+1552) = size
  binding : readLE m 1 (pool+(selector-1)/2+1592) = id
  bank : id < 64
  pointer : readLE m 8 (pool+1568) = table
  previous : readLE m 4 (Cursor.position table selector) = prev
  live : readLE m 4 (pool+24 * id+12) = count

private theorem Pending.fits (pending : Pending domain v w pc m id op pool)
    (hit : Link.AtPC text domain s fuel cursor w m) : ∀ i, w i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨x, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change x.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact x.isLt
  rw [pending.fixed i (by simp [volatile]; omega) (by omega) (by simp [BankOp.slots]; omega)]
  exact pending.stack.fits i

theorem CallCode.invoke
    (code : CallCode (loadLinked text 0) start word cursor)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+248) w m)
    (frame : Pending domain v w pc m id op pool)
    (sel : readLE m 4 (BankOp.base v+16) = selector)
    (arg : readLE m 4 (BankOp.base v+36) = n)
    (req : Request domain v m pool selector table size id prev count) :
    ∃ u, Pending domain v u pc m id op pool ∧ u 13 = BankOp.base v+32 ∧
      u 14 = BankOp.base v+8 ∧
      Input domain u (start+255) m selector n table size id prev count ∧
      Link.AtPC text domain s (fuel+7) cursor u m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := req.machine
  let u := put (cursorArgs rv w pool selector n) 1 (address (start+255))
  have setup : Link.AtPC text domain s (fuel+5) (start+253)
      (cursorArgs rv w pool selector n) m := by
    apply hit.then_segment image (by decide)
    rw [code.setup, frame.machine, frame.sp,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (BankOp.base v) 16 = BankOp.base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (BankOp.base v) 36 = BankOp.base v+36 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load req.mapped req.deques ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) sel ?_
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) arg
      (Link.Reaches.tail _ _ _ _)
  have invoke : Link.AtPC text domain s (fuel+7) cursor u m :=
    setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have now : Pending domain v u pc m id op pool := by
    refine ⟨?_, frame.deques, frame.bank, frame.index, frame.dst, frame.machine⟩
    unfold u cursorArgs
    iterate 6 refine BankOp.Frame.put ?_ _ _ (by decide)
    exact frame.toFrame
  have bank : u 13 = BankOp.base v+32 := by
    change rv.plus (w 2) 32 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have age : u 14 = BankOp.base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨u, now, bank, age, ⟨⟨now.fits invoke, rfl, ?_, ?_⟩, ?_, rfl, rfl, req.valid,
    req.small, arg ▸ read_fits m 4 _, req.cursorCount, req.binding, req.bank, req.pointer,
    req.previous, req.live⟩, invoke⟩
  · rw [now.sp]
    exact req.room
  · unfold base
    rw [now.sp]
    exact req.stack
  rw [now.sp, bank, age]
  exact req.space

theorem CallCode.run
    (code : CallCode (loadLinked text 0) start word cursor)
    (layout : BankOp.Layout (loadLinked text 0) start)
    (linked : Code (loadLinked text 0) cursor)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+248) w m)
    (frame : Pending domain v w pc m id op pool)
    (sel : readLE m 4 (BankOp.base v+16) = selector)
    (arg : readLE m 4 (BankOp.base v+36) = n)
    (req : Request domain v m pool selector table size id prev count) :
    Link.ThroughMemory text domain (fun back =>
      Returned text domain back v pc start id op pool (Cursor.position table selector) m
        (resolved selector prev n count)) s := by
  obtain ⟨u, saved, bank, age, input, invoke⟩ := code.invoke image hit frame sel arg req
  apply (linked.run image invoke input).map
  intro back result
  rw [bank, age] at result
  exact code.resume layout image saved req.bank req.above req.space.apart result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
