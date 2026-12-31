import WalkSpecial

/-! REDUCE consumes two operands and a flags byte before it can
  report a marker. The sign bit and low three bits do not affect framing. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pairArgs (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.plus 0 2)) 8 (op.plus (w 12) 0)
  put (put t 10 (op.plus (w 12) 0)) 12 (op.plus 0 0)

def flagArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 40)) 10 (op.plus (w 8) 0)

def flagResult (op : Alu) (w : Registers) (n : Nat) :=
  let bits := op.mask n 0x70
  let ok := op.ltU bits 0x30
  let t := put (put (put w 10 n) 10 bits) 10 ok
  put (put t 11 (op.plus 0 2)) 10 (op.subWord (op.plus 0 2) ok)

structure Reduction (text : List Nat) (start byte take : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  skip : Link.Leaf text take rsTakeBytes
  exit_ : ScanExit text start
  pair : ∀ op w, runSegment (loadLinked text 0) op 6 (start+378) w =
    runSegment (loadLinked text 0) op 2 (start+382) (pairArgs op w)
  first : Replay.callTarget (loadLinked text 0) (start+382) = some (address take)
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (start+384) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (start+385)) w
  flag : ∀ op w, runSegment (loadLinked text 0) op 4 (start+385) w =
    runSegment (loadLinked text 0) op 2 (start+387) (flagArgs op w)
  second : Replay.callTarget (loadLinked text 0) (start+387) = some (address byte)
  read : ∀ w, runSegment (loadLinked text 0) rv 1 (start+389) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (start+390)) w
  result : ∀ op w, runSegment (loadLinked text 0) op 6 (start+390) w =
    .read 1 (op.plus (w 2) 40) fun n => .tail (address (start+144)) (flagResult op w n)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b flags : UInt8}

theorem flag_status (w : Registers) (b : UInt8) :
    stepStatus (flagResult rv w b.toNat 10) = if b.toNat / 8 % 16 < 6 then 3 else 2 := by
  have value (op : Alu) : flagResult op w b.toNat 10 =
      op.subWord (op.plus 0 2) (op.ltU (op.mask b.toNat 0x70) 0x30) := rfl
  rw [value]
  exact (show ∀ i : Fin 256, stepStatus
    (rv.subWord (rv.plus 0 2) (rv.ltU (rv.mask i.val 0x70) 0x30)) =
      if i.val / 8 % 16 < 6 then 3 else 2 by decide +kernel) b.toFin

theorem Reduction.classify (code : Reduction text start byte take)
    (hit : Link.AtPC text domain s fuel (start+390) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (field : readLE a 1 (base v+40) = flags.toNat) :
    Status text domain s v pc a (if flags.toNat / 8 % 16 < 6 then 3 else 2) := by
  have := h.top
  have := h.room
  have := h.fits 2
  have next : Link.AtPC text domain s (fuel+6) (start+144) (flagResult rv w flags.toNat) a := by
    apply hit.then_segment code.leaf.toImage (by decide)
    rw [code.result, frame.sp,
      show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field
      (Link.Reaches.tail _ _ _ _)
  rw [← flag_status w]
  apply code.exit_.packed next
  unfold flagResult
  iterate 5 refine Frame.write ?_ _ _ (by decide)
  exact frame

theorem Outside.local (same : Outside v a m) (h : Caller domain v pc p len) {dst : Nat}
    (low : dst < 56) : Outside v (localByte v len dst bs a) m := by
  have := h.top
  have := h.room
  intro i stack cursor
  exact (localByte.outside i (by omega) cursor).trans (same i stack cursor)

theorem Reduction.readFlag (code : Reduction text start byte take)
    (hit : Link.AtPC text domain s fuel (start+385) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 8 = v 12)
    (x y : UInt8) :
    OperandStep text domain s v pc p len m (ReleaseReductionFields.frame (x::y::bs)) := by
  have setup := code.flag rv w
  rw [Replay.direct_call code.second] at setup
  have call := hit.then_tail code.leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (flagArgs rv w) 1 (address (start+389))) a := by
    unfold flagArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 8) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : rv.plus (w 2) 40 = base v+40 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, _, live, status, back, rest⟩ := args.byte code.leaf call (next := start+389) rfl
    reader dst (by decide) h input
  have test := code.read t
  refine ⟨_, same.local (bs := bs) h (by decide : 40 < 56), ?_⟩
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    have out := code.exit_.packed (back.then_tail code.leaf.toImage (by decide) test) live
    rw [zero] at out
    exact out
  | cons flags tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    have out := code.classify (back.then_tail code.leaf.toImage (by decide) test)
      live h (flags := flags) localByte.value
    rw [ReleaseReductionFields.frame]
    by_cases ok : flags.toNat / 8 % 16 < 6
    · rw [if_pos ok] at out ⊢
      exact ⟨out, rest⟩
    rw [if_neg ok] at out ⊢
    exact out

theorem Reduction.run (code : Reduction text start byte take) :
    Parses text (start+378) bs (ReleaseReductionFields.frame bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have setup := code.pair rv w
  rw [Replay.direct_call code.first] at setup
  have call := hit.then_tail code.leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (pairArgs rv w) 1 (address (start+384))) a := by
    unfold pairArgs
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  obtain ⟨u, abi, out⟩ := operand_skip code.skip call (pc := start+384) (k := 2)
    rfl reader rfl rfl h.header input
  have test := code.test u
  by_cases ok : 2 ≤ bs.length
  · rw [if_pos ok] at out
    obtain ⟨one, back, rest⟩ := out
    rw [if_neg (by omega)] at test
    have arg : u 8 = v 12 := (abi 8 rfl).trans reader
    have step := back.then_tail code.leaf.toImage (by decide) test
    match bs with
    | [] | [_] => contradiction
    | x::y::tail => exact code.readFlag step (args.advance h abi) h rest same.advance arg x y
  rw [if_neg ok] at out
  obtain ⟨zero, back⟩ := out
  rw [if_pos zero] at test
  have status := code.exit_.packed (back.then_tail code.leaf.toImage (by decide) test)
    (args.keep (fun i _ q => abi i q) (fun _ _ _ => rfl))
  rw [zero] at status
  have short : ReleaseReductionFields.frame bs = none := by
    match bs with
    | [] | [_] => rfl
    | _::_::_ => simp at ok
  rw [short]
  exact ⟨_, same, status⟩

theorem Reduction.rule (code : Reduction text start byte take)
    (family : b.toNat / 16 = 10) : Special text start b bs := by
  obtain ⟨loop, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg (no_extended (by rw [family]; decide) ff), family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical ReleaseControl.frame dir current depth b bs = ReleaseReductionFields.frame bs := by
    cases ok : ReleaseReductionFields.frame bs <;>
      simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [eq, family]
  exact code.run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
