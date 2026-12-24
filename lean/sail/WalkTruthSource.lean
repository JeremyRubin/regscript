import WalkTruthArm

/-! Pass the machine and selector to rs_source. Its 16-byte
  destination is the local span below the first enter_branch spill.
  Record the registers needed when execution returns. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}

structure SourceCall (v w : Registers) (start n mid stop : Nat) (sel : UInt8) : Prop where
  abi : SourceOp.Args w (start+628) sel
  machine : w 10 = v 10
  out : w 12 = layout.bottom v+8
  savedMachine : w 19 = v 10
  savedReader : w 21 = v 12
  savedSlot : w 20 = v 12+12*n+24
  savedSelector : w 18 = sel.toNat
  splitPC : w 8 = mid
  resume : w 9 = stop

private theorem prepared (op : Alu) (w : Registers) (back : Nat) :
    let t := put (sourceRegs op w) 1 back
    t 1 = back ∧ t 2 = w 2 ∧ t 10 = w 10 ∧ t 11 = op.plus (w 13) 0 ∧
    t 12 = op.plus (w 2) 8 ∧ t 19 = op.plus (w 10) 0 ∧ t 21 = op.plus (w 11) 0 ∧
    t 20 = op.plus (w 12) 0 ∧ t 18 = op.plus (w 13) 0 ∧ t 8 = w 8 ∧ t 9 = w 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TruthCode.sourceCall (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+620) w a)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (fields : Target v w n mid stop) (stack : Stack domain v) (small : n < 36)
    (machine : w 10 = v 10) (room : v 10+360 ≤ 2^64) (cond : w 13 = sel.toNat) :
    ∃ t, Nested layout domain v pc u m t a ∧ SourceCall v t start n mid stop sel ∧
      Link.AtPC text domain s (fuel+8) source t a := by
  let t := put (sourceRegs rv w) 1 (address (start+628))
  have step := code.setup rv w
  rw [Replay.direct_call code.call] at step
  refine ⟨t, ?_, ?_, hit.then_tail image (by decide) step⟩
  · unfold t sourceRegs
    iterate 7 refine Nested.write ?_ _ _ (by decide)
    exact live
  have := layout.top h
  change layout.bottom v+80 = base v at this
  have := h.top
  have := h.fits 2
  have := stack.room
  have := h.fits 10
  have := h.fits 12
  have := sel.toNat_lt
  obtain ⟨link, _, arg, selector, out, saved, rd, slot, kept, left, right⟩ :=
    prepared rv w (address (start+628))
  rw [cond, show rv.plus sel.toNat 0 = sel.toNat from Nat.mod_eq_of_lt (by omega)]
    at selector kept
  rw [live.sp, show rv.plus (layout.bottom v) 8 = layout.bottom v+8 from
    Nat.mod_eq_of_lt (by omega)] at out
  rw [machine] at arg saved
  rw [fields.reader] at rd
  rw [fields.slot] at slot
  change t 10 = v 10 at arg
  change t 12 = layout.bottom v+8 at out
  exact ⟨⟨link, code.room, selector, by rw [arg]; exact room, by rw [out]; omega⟩,
    arg, out, saved.trans (Nat.mod_eq_of_lt (by omega)),
    rd.trans (Nat.mod_eq_of_lt (by omega)), slot.trans (Nat.mod_eq_of_lt (by omega)),
    kept, left.trans fields.splitPC, right.trans fields.resume⟩

theorem SourceCall.stored (call : SourceCall v w start n mid stop sel)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (ptr count : Nat) :
    Nested layout domain v pc u m w (SourceOp.output w ptr count a) := by
  rw [SourceOp.output, call.out, Nat.add_assoc (layout.bottom v)]
  exact (live.store h (layout.inner h (by decide) (by decide)) ptr).store
    h (layout.inner h (by decide) (by decide)) count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
