import WalkLoopCharge
import WalkRewind

/-! The stack push records a twelve-byte slot, initializes ordinals
  in execution mode, narrows the reader and increments both depths. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def place (op : Alu) (w : Registers) (depth outer : Nat) :=
  let four := op.left depth 2
  let wide := op.left depth 4
  let stride := op.minus wide four
  let t := put (put (put (put w 16 depth) 15 outer) 17 four) 16 wide
  let t := put (put t 16 stride) 16 (op.plus (w 8) stride)
  put t 14 (op.plus (w 14) (w 11))

def deeper (op : Alu) (w : Registers) (depth loops : Nat) :=
  let t := put (put (put w 14 (op.left (w 14) 32)) 10 (op.signed 32 depth)) 11 (op.signed 32 loops)
  let t := put t 14 (extendWord op (w 14))
  put (put t 10 (op.plus (t 10) 1)) 11 (op.plus (t 11) 1)

structure PushLoop (code : List Insn) (start : Nat) : Prop where
  locate : ∀ op w, runSegment code op 8 (start+121) w =
    .read 4 (op.plus (w 8) 460) fun depth =>
    .read 1 (op.plus (w 10) 64) fun outer =>
      let t := place op w depth outer
      if w 13 ≠ 0 then .tail (address (start+293)) t else .tail (address (start+129)) t
  visits : ∀ op w, runSegment code op 3 (start+129) w =
    .read 1 (op.plus (w 2) 56) fun n =>
      .tail (address (start+294)) (put (put w 17 n) 17 (op.plus n 1))
  single : ∀ op w, runSegment code op 1 (start+293) w =
    .tail (address (start+294)) (put w 17 (op.plus 0 1))
  save : ∀ op w, runSegment code op 7 (start+294) w =
    .read 4 (op.plus (w 8) 464) fun loops =>
    .write 4 (op.plus (w 16) 24) (op.low (w 12)) <|
    .write 4 (op.plus (w 16) 28) (op.low (w 14)) <|
    .write 1 (op.plus (w 16) 32) (op.byte (w 15)) <|
    .write 1 (op.plus (w 16) 33) (op.byte (w 11)) <|
    .write 2 (op.plus (w 16) 34) (op.half (w 17)) <|
    if w 13 ≠ 0 then .tail (address (start+305)) (put w 5 loops)
    else .tail (address (start+301)) (put w 5 loops)
  ordinal : ∀ op w, runSegment code op 4 (start+301) w =
    let t := put (put w 5 (op.plus (w 8) (w 5))) 11 (op.plus 0 256)
    .write 1 (op.plus (t 5) 456) (op.byte 0) <|
    .write 2 (op.plus (w 10) 64) (op.half (t 11)) <|
      .tail (address (start+305)) t
  depths : ∀ op w, runSegment code op 9 (start+305) w =
    .read 4 (op.plus (w 8) 460) fun depth =>
    .read 4 (op.plus (w 8) 464) fun loops =>
      let t := deeper op w depth loops
      .write 8 (op.plus (w 8) 8) (t 14) <|
      .write 4 (op.plus (w 8) 460) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 464) (op.low (t 11)) <|
        .tail (address (start+314)) t
  complete : ∀ w, runSegment code rv 4 (start+314) w =
    .tail (address (start+439)) (put (put w 10 (rv.plus 0 1)) 11 (rv.plus 0 1))

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n j fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {x : Prefix} {ord : UInt8}

theorem push_stride (n : Nat) (small : n < 36) :
    rv.minus (rv.left n 4) (rv.left n 2) = 12*n := by
  exact (show ∀ i : Fin 36, rv.minus (rv.left i.val 4) (rv.left i.val 2) = 12 * i.val by
    decide +kernel) ⟨n, small⟩

def Prefix.stop (x : Prefix) (len : Nat) := len-x.rest.length+x.width.toNat

def Prefix.visits (x : Prefix) (v : Registers) :=
  if v 11 ≠ 0 then 1 else x.last.toNat+1

theorem Prefix.visits_bound (x : Prefix) (v : Registers) :
    0 < x.visits v ∧ x.visits v ≤ 256 := by
  have := x.last.toNat_lt
  unfold visits
  split <;> omega

theorem Body.stop (h : Body domain v pc p len x w m) : x.stop len ≤ len := by
  have := h.fits
  have := h.input.remaining
  unfold Prefix.stop
  omega

theorem PushLoop.located (code : PushLoop (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+121) w m) (h : Body domain v pc p len x w m)
    (machine : w 10 = v 10) (mode : w 13 = v 11) (stack : Stack domain v)
    (depth : readLE m 4 (v 12+460) = n)
    (room : v 10+66 ≤ 2^64) (mapped : Mapped domain 1 (v 10+64))
    (outer : readLE m 1 (v 10+64) = ord.toNat) :
    Link.AtPC text domain s (fuel+8) (if v 11 ≠ 0 then start+293 else start+129)
      (place rv w n ord.toNat) m := by
  have := stack.room
  apply hit.then_segment image (k := 8) (by decide)
  rw [code.locate, h.regs.reader, machine,
    show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 64 = v 10+64 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) depth ?_
  refine Link.Reaches.load mapped outer ?_
  dsimp only
  rw [mode]
  split <;> exact Link.Reaches.tail _ _ _ _

structure SlotRegs (v : Registers) (len n : Nat) (x : Prefix) (ord : UInt8)
    (w : Registers) : Prop where
  machine : w 10 = v 10
  width : w 11 = x.width.toNat
  rd : w 8 = v 12
  limit : w 12 = len
  stop : w 14 = x.stop len
  mode : w 13 = v 11
  outer : w 15 = ord.toNat
  slot : w 16 = v 12+12*n

structure PushRegs (v : Registers) (len n : Nat) (x : Prefix) (ord : UInt8)
    (w : Registers) : Prop extends SlotRegs v len n x ord w where
  visits : w 17 = x.visits v

theorem SlotRegs.put17 (regs : SlotRegs v len n x ord w) (k : Nat) :
    SlotRegs v len n x ord (put w 17 k) :=
  ⟨regs.machine, regs.width, regs.rd, regs.limit, regs.stop, regs.mode, regs.outer, regs.slot⟩

private theorem place_values (h : Body domain v pc p len x w m)
    (stack : Stack domain v) (small : n < 36) (outer : Nat) :
    place rv w n outer 14 = x.stop len ∧ place rv w n outer 16 = v 12+12*n := by
  have fields (op : Alu) : place op w n outer 14 = op.plus (w 14) (w 11) ∧
      place op w n outer 16 = op.plus (w 8) (op.minus (op.left n 4) (op.left n 2)) :=
    ⟨rfl, rfl⟩
  have := stack.room
  have := h.input.fits
  rw [(fields rv).1, (fields rv).2, h.regs.reader, h.pos, h.width, push_stride n small]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.stop h.input.fits), Nat.mod_eq_of_lt (by omega)⟩

theorem Body.location (h : Body domain v pc p len x w m) (machine : w 10 = v 10) (mode : w 13 = v 11)
    (stack : Stack domain v) (small : n < 36) (ord : UInt8) :
    Frame domain v pc (place rv w n ord.toNat) m ∧
      SlotRegs v len n x ord (place rv w n ord.toNat) := by
  have vals := place_values h stack small ord.toNat
  refine ⟨?_, machine, h.width, h.regs.reader, h.limit, vals.1, mode, rfl, vals.2⟩
  unfold place
  repeat first | exact h.frame | refine Frame.write ?_ _ _ (by decide)

theorem PushLoop.prepare (code : PushLoop (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if v 11 ≠ 0 then start+293 else start+129) w m)
    (frame : Frame domain v pc w m) (regs : SlotRegs v len n x ord w)
    (last : readLE m 1 (base v+56) = x.last.toNat) (caller : Caller domain v pc p len) :
    ∃ cost t, Frame domain v pc t m ∧ PushRegs v len n x ord t ∧
      Link.AtPC text domain s cost (start+294) t m := by
  by_cases scan : v 11 ≠ 0
  · rw [if_pos scan] at hit
    have visit : rv.plus 0 1 = x.visits v := by rw [Prefix.visits, if_pos scan]; rfl
    have step := hit.then_tail image (by decide) (code.single rv _)
    refine ⟨_, _, ?_, ?_, step⟩
    · exact frame.write 17 (rv.plus 0 1) (by decide)
    exact ⟨regs.put17 _, visit⟩
  rw [if_neg scan] at hit
  have := caller.top
  have := caller.fits 2
  have := x.last.toNat_lt
  have visit : rv.plus x.last.toNat 1 = x.visits v := by
    rw [Prefix.visits, if_neg scan]
    exact Nat.mod_eq_of_lt (by omega)
  have done : Link.AtPC text domain s (fuel+3) (start+294)
      (put (put w 17 x.last.toNat) 17 (rv.plus x.last.toNat 1)) m := by
    apply hit.then_segment image (by decide)
    rw [code.visits, frame.sp,
      show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => caller.stack i (by omega) (by omega)) last
      (Link.Reaches.tail _ _ _ _)
  refine ⟨_, _, ?_, ?_, done⟩
  · exact (frame.write 17 x.last.toNat (by decide)).write 17 (rv.plus x.last.toNat 1) (by decide)
  exact ⟨(regs.put17 _).put17 _, visit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
