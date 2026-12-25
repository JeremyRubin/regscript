import WalkLoop

/-! Each REPEAT operand is read with the same leaf. The two return
  branches preserve a partial read if the second operand is absent. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader fuel loops : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

theorem Frame.guard (frame : Frame domain v pc w m) :
    Frame domain v pc (guarded rv w loops) m := by
  unfold guarded
  repeat first | exact frame | refine Frame.write ?_ _ _ (by decide)

def firstCall (start : Nat) (w : Registers) :=
  put (firstArgs rv w) 1 (address (start+129))

def secondCall (start : Nat) (w : Registers) :=
  put (secondArgs rv w) 1 (address (start+134))

private theorem Frame.first (frame : Frame domain v pc w m) :
    Frame domain v pc (firstCall start w) m := by
  unfold firstCall firstArgs
  repeat first | exact frame | refine Frame.write ?_ _ _ (by decide)

private theorem Frame.second (frame : Frame domain v pc w m) :
    Frame domain v pc (secondCall start w) m := by
  unfold secondCall secondArgs
  repeat first | exact frame | refine Frame.write ?_ _ _ (by decide)

structure LoopRegs (v w : Registers) : Prop where
  machine : w 8 = v 10
  scan : w 9 = v 11
  reader : w 18 = v 12

theorem LoopRegs.keep (r : LoopRegs v w) (abi : Preserved w t) : LoopRegs v t :=
  ⟨(abi 8 rfl).trans r.machine, (abi 9 rfl).trans r.scan, (abi 18 rfl).trans r.reader⟩

theorem LoopEntry.first (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+123) w m) (frame : Frame domain v pc w m)
    (machine : w 18 = v 10) (scan : w 9 = v 11) (rd : w 12 = v 12)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs) :
    let a := localByte v len 24 bs m
    ∃ u, LoopRegs v u ∧ Frame domain v pc u a ∧
      Link.AtPC text domain s (fuel+19) (if bs = [] then start+141 else start+130) u a ∧
      OperandReader (v 12) p len a bs.tail := by
  have setup := loop.code.first rv w
  rw [Replay.direct_call loop.code.callOne] at setup
  have call : Link.AtPC text domain s (fuel+6) reader (firstCall start w) m :=
    hit.then_tail loop.leaf.toImage (by decide) setup
  have fields : LoopRegs v (firstCall start w) := by
    refine ⟨?_, scan, ?_⟩
    · change rv.plus (w 18) 0 = v 10
      rw [machine]; exact Nat.mod_eq_of_lt (h.fits 10)
    change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : firstCall start w 11 = base v+24 := by
    change rv.plus (w 2) 24 = _
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, after, tail⟩ := frame.first.byte loop.leaf call
    (next := start+129) rfl fields.reader dst (by decide) h input
  have test := loop.code.testOne u
  rw [status] at test
  refine ⟨u, fields.keep abi, live, ?_, tail⟩
  cases bs <;> simp only [List.head?_nil, List.head?_cons, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil,
    Nat.one_ne_zero] at test ⊢ <;> exact after.then_tail loop.leaf.toImage (by decide) test

theorem LoopEntry.second (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+130) w m) (frame : Frame domain v pc w m)
    (regs : LoopRegs v w) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs) :
    let a := localByte v len 8 bs m
    ∃ u, LoopRegs v u ∧ Frame domain v pc u a ∧
      Link.AtPC text domain s (fuel+17) (if bs = [] then start+141 else start+135) u a ∧
      OperandReader (v 12) p len a bs.tail := by
  have setup := loop.code.second rv w
  rw [Replay.direct_call loop.code.callTwo] at setup
  have call : Link.AtPC text domain s (fuel+4) reader (secondCall start w) m :=
    hit.then_tail loop.leaf.toImage (by decide) setup
  have fields : LoopRegs v (secondCall start w) := ⟨regs.machine, regs.scan, regs.reader⟩
  have rd : secondCall start w 10 = v 12 := by
    change rv.plus (w 18) 0 = v 12
    rw [regs.reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : secondCall start w 11 = base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, after, tail⟩ := frame.second.byte loop.leaf call
    (next := start+134) rfl rd dst (by decide) h input
  have test := loop.code.testTwo u
  rw [status] at test
  refine ⟨u, fields.keep abi, live, ?_, tail⟩
  cases bs <;> simp only [List.head?_nil, List.head?_cons, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil,
    Nat.one_ne_zero] at test ⊢ <;> exact after.then_tail loop.leaf.toImage (by decide) test

theorem LoopEntry.size (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+135) w m) (frame : Frame domain v pc w m)
    (regs : LoopRegs v w) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs)
    (width : readLE m 1 (base v+8) = b.toNat) :
    Link.AtPC text domain s (fuel+6) (if b.toNat ≤ bs.length then start+368 else start+141)
      (lengthTest rv w len (len-bs.length) b.toNat) m := by
  have := input.room
  have := input.remaining
  have := input.fits
  have := h.top
  have := h.fits 2
  apply hit.then_segment loop.leaf.toImage (k := 6) (by decide)
  rw [loop.code.size, regs.reader, frame.sp,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.size ?_
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.pos ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) width ?_
  have val (op : Alu) (t : Registers) : lengthTest op t len (len-bs.length) b.toNat 14 =
      op.minus len (len-bs.length) := rfl
  have left : rv.minus len (len-bs.length) = bs.length := by
    change (len + 2^64 - (len-bs.length)) % 2^64 = _
    omega
  dsimp only
  rw [val, left]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Frame.lengthTest (frame : Frame domain v pc w m) (len pos n : Nat) :
    Frame domain v pc (WalkBatch.lengthTest rv w len pos n) m := by
  unfold WalkBatch.lengthTest
  repeat first | exact frame | refine Frame.write ?_ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
