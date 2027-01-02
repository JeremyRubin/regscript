import WalkReadTag

/-! REDUCE consumes two operands. Only the long form has a third
flags byte which may signal an unassigned reduction. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def rhsArgs (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus 0 1)) 10 (op.plus (w 8) 0)) 12 (op.plus 0 0)

def checkLhs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 11 (op.signed 8 n)) 10 (op.plus 0 1)

def flagArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 24)) 10 (op.plus (w 8) 0)

def flagResult (op : Alu) (w : Registers) (n : Nat) :=
  let bits := op.mask n 0x70
  let ok := op.ltU bits 0x30
  let t := put (put (put w 10 n) 10 bits) 10 ok
  put (put t 11 (op.plus 0 2)) 10 (op.subWord (op.plus 0 2) ok)

structure Reduction (text : List Nat) (start byte take : Nat) : Prop where
  lhs : ReadTag text start (start+487) byte
  skip : Link.Leaf text take rsTakeBytes
  rhs : ∀ op w, runSegment (loadLinked text 0) op 5 (start+493) w =
    runSegment (loadLinked text 0) op 2 (start+496) (rhsArgs op w)
  first : Replay.callTarget (loadLinked text 0) (start+496) = some (address take)
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (start+498) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+499)) w
  form : ∀ op w, runSegment (loadLinked text 0) op 3 (start+499) w =
    .read 1 (op.plus (w 2) 24) fun n =>
      if op.signedKey (op.signed 8 n) < op.signedKey 0 then
        .tail (address (start+154)) (checkLhs op w n)
      else .tail (address (start+502)) (checkLhs op w n)
  flag : ∀ op w, runSegment (loadLinked text 0) op 4 (start+502) w =
    runSegment (loadLinked text 0) op 2 (start+504) (flagArgs op w)
  second : Replay.callTarget (loadLinked text 0) (start+504) = some (address byte)
  read : ∀ w, runSegment (loadLinked text 0) rv 1 (start+506) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+507)) w
  result : ∀ op w, runSegment (loadLinked text 0) op 6 (start+507) w =
    .read 1 (op.plus (w 2) 24) fun n => .tail (address (start+154)) (flagResult op w n)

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
    (hit : Link.AtPC text domain s fuel (start+507) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (field : readLE a 1 (base v+24) = flags.toNat) :
    Status text domain s v pc a (if flags.toNat / 8 % 16 < 6 then 3 else 2) := by
  have := h.top
  have := h.room
  have := h.fits 2
  have next : Link.AtPC text domain s (fuel+6) (start+154) (flagResult rv w flags.toNat) a := by
    apply hit.then_segment code.lhs.leaf.toImage (by decide)
    rw [code.result, frame.sp,
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field
      (Link.Reaches.tail _ _ _ _)
  rw [← flag_status w]
  apply code.lhs.exit_.packed next
  unfold flagResult
  iterate 5 refine Frame.write ?_ _ _ (by decide)
  exact frame

theorem Reduction.readFlag (code : Reduction text start byte take)
    (hit : Link.AtPC text domain s fuel (start+502) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 8 = v 12)
    (x y : UInt8) :
    OperandStep text domain s v pc p len m (ReleaseReductionFields.frame (x::y::bs)) := by
  have setup := code.flag rv w
  rw [Replay.direct_call code.second] at setup
  have call := hit.then_tail code.lhs.leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (flagArgs rv w) 1 (address (start+506))) a := by
    unfold flagArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 8) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : rv.plus (w 2) 24 = base v+24 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, _, live, status, back, rest⟩ := args.byte code.lhs.leaf call (next := start+506) rfl
    reader dst (by decide) h input
  have test := code.read t
  refine ⟨_, same.local (bs := bs) h (by decide : 24 < 56), ?_⟩
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    have out := code.lhs.exit_.packed (back.then_tail code.lhs.leaf.toImage (by decide) test) live
    rw [zero] at out
    exact out
  | cons flags tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    have out := code.classify (back.then_tail code.lhs.leaf.toImage (by decide) test)
      live h (flags := flags) localByte.value
    rw [ReleaseReductionFields.frame]
    by_cases ok : flags.toNat / 8 % 16 < 6
    · rw [if_pos ok] at out ⊢
      exact ⟨out, rest⟩
    rw [if_neg ok] at out ⊢
    exact out

def reductionFrame (bs : List UInt8) :=
  if bs.headD 0 ≥ 128 then Wire.fixed 2 bs else ReleaseReductionFields.frame bs

theorem Reduction.formStep (code : Reduction text start byte take)
    (hit : Link.AtPC text domain s fuel (start+499) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 8 = v 12)
    (x y : UInt8) (tag : readLE a 1 (base v+24) = x.toNat) :
    OperandStep text domain s v pc p len m (reductionFrame (x::y::bs)) := by
  have := h.top
  have := h.room
  have := h.fits 2
  have sign : rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0 ↔ x ≥ 128 :=
    (show ∀ i : Fin 256, rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔
      UInt8.ofFin i ≥ 128 by decide +kernel) x.toFin
  have step : Link.AtPC text domain s (fuel+3) (if x ≥ 128 then start+154 else start+502)
      (checkLhs rv w x.toNat) a := by
    apply hit.then_segment code.lhs.leaf.toImage (by decide)
    rw [code.form, frame.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) tag ?_
    simp only [sign]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Frame domain v pc (checkLhs rv w x.toNat) a :=
    (frame.write 11 _ (by decide)).write 10 _ (by decide)
  rw [reductionFrame, List.headD_cons]
  split
  · next short =>
      rw [if_pos short] at step
      exact ⟨a, same, code.lhs.exit_.packed step live, input⟩
  next long =>
    rw [if_neg long] at step
    exact code.readFlag step live h input same rd x y

theorem Reduction.run (code : Reduction text start byte take) :
    Parses text (start+487) bs (reductionFrame bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have first := code.lhs.run hit frame h input same rd
  cases bs with
  | nil => exact first
  | cons x xs =>
    obtain ⟨n,t,z,next,live,saved,tag,rest,away⟩ := first
    have setup := code.rhs rv t
    rw [Replay.direct_call code.first] at setup
    have call := next.then_tail code.skip.toImage (by decide) setup
    have args : Frame domain v pc (put (rhsArgs rv t) 1 (address (start+498))) z := by
      unfold rhsArgs
      iterate 4 refine Frame.write ?_ _ _ (by decide)
      exact live
    have reader : rv.plus (t 8) 0 = v 12 := by rw [saved]; exact Nat.mod_eq_of_lt (h.fits 12)
    obtain ⟨u, abi, out⟩ := operand_skip code.skip call (pc := start+498) (k := 1)
      rfl reader rfl rfl h.header rest
    have test := code.test u
    cases xs with
    | nil =>
      rw [if_neg (by decide)] at out
      obtain ⟨zero, back⟩ := out
      rw [if_pos zero] at test
      have status := code.lhs.exit_.packed (back.then_tail code.skip.toImage (by decide) test)
        (args.keep (fun i _ q => abi i q) (fun _ _ _ => rfl))
      rw [zero] at status
      rw [show reductionFrame [x] = none by unfold reductionFrame; split <;> rfl]
      exact ⟨_, away, status⟩
    | cons y ys =>
      rw [if_pos (by simp)] at out
      obtain ⟨one, back, tail⟩ := out
      rw [if_neg (by omega)] at test
      have arg : u 8 = v 12 := (abi 8 rfl).trans saved
      have step := back.then_tail code.skip.toImage (by decide) test
      refine code.formStep step (args.advance h abi) h tail away.advance arg x y ?_
      have := h.top
      have := h.room
      have := h.reader
      exact Eq.trans (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))) tag

theorem Reduction.rule (code : Reduction text start byte take)
    (family : b.toNat / 16 = 10) : Special text start b bs := by
  obtain ⟨loop, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg (no_extended (by rw [family]; decide) ff), family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical Extensions.reader dir current depth b bs = reductionFrame bs := by
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [family]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem ff]
    simp only [Extensions.Packing.scan_ordinary mem, family, reductionFrame]
    by_cases short : bs.headD 0 ≥ 128
    · simp only [short, and_true, ↓reduceIte]
      cases Wire.fixed 2 bs <;> rfl
    simp only [short, and_false, ↓reduceIte]
    cases ok : ReleaseReductionFields.frame bs <;>
      simp [ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [eq, family]
  exact code.run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
