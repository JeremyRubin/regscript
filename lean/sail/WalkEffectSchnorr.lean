import WalkEffect
import WalkReadTag

/-! Short Schnorr consumes exactly two bytes. Both short reads return
through the walker's status check, including EOF on the second byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Effect

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def firstArgs (op : Alu) (w : Registers) :=
  let t := put w 11 (op.plus (w 2) 8)
  put (put t 18 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

def secondArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 55)) 10 (op.plus (w 18) 0)

structure Schnorr (code : List Insn) (start byte : Nat) : Prop where
  first : ∀ op w, runSegment code op 5 (start+183) w =
    runSegment code op 2 (start+186) (firstArgs op w)
  call : Replay.callTarget code (start+186) = some (address byte)
  test : ∀ w, runSegment code rv 1 (start+188) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+189)) w
  second : ∀ op w, runSegment code op 4 (start+189) w =
    runSegment code op 2 (start+191) (secondArgs op w)
  read : Replay.callTarget code (start+191) = some (address byte)
  mode : ∀ w, runSegment code rv 1 (start+193) w =
    if w 8 ≠ 0 then .tail (address (start+154)) w else .tail (address (start+194)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8}

theorem Schnorr.secondByte (code : Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+189) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (rd : w 18 = v 12) :
    let z := localByte v len 55 bs a
    ∃ u n, Frame domain v pc u z ∧ u 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s n (start+193) u z ∧ OperandReader (v 12) p len z bs.tail ∧
      u 8 = w 8 ∧ u 19 = w 19 := by
  have setup := code.second rv w
  rw [Replay.direct_call code.read] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (secondArgs rv w) 1 (address (start+193))) a := by
    unfold secondArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 18) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : rv.plus (w 2) 55 = base v+55 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, back, rest⟩ := args.byte leaf call (next := start+193) rfl
    reader dst (by decide) h input
  exact ⟨u, _, live, status, back, rest, abi 8 rfl, abi 19 rfl⟩

theorem Schnorr.firstByte (code : Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+183) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (rd : w 12 = v 12) :
    let z := localByte v len 8 bs a
    ∃ u n, Frame domain v pc u z ∧ u 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s n (start+188) u z ∧ OperandReader (v 12) p len z bs.tail ∧
      u 8 = w 8 ∧ u 19 = w 19 ∧ u 18 = v 12 := by
  have setup := code.first rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (firstArgs rv w) 1 (address (start+188))) a := by
    unfold firstArgs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : rv.plus (w 2) 8 = base v+8 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, back, rest⟩ := args.byte leaf call (next := start+188) rfl
    reader dst (by decide) h input
  exact ⟨u, _, live, status, back, rest, abi 8 rfl, abi 19 rfl, (abi 18 rfl).trans reader⟩

private theorem Schnorr.finish (code : Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+189) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 18 = v 12)
    (scan : w 8 ≠ 0) (x : UInt8) :
    OperandStep text domain s v pc p len m (Wire.fixed 2 (x::bs)) := by
  obtain ⟨u, _, live, status, back, rest, flag, _⟩ := code.secondByte leaf hit frame h input rd
  have test := code.mode u
  rw [if_pos (show u 8 ≠ 0 from fun eq => scan (flag.symm.trans eq))] at test
  have out := exit_.packed (back.then_tail leaf.toImage (by decide) test) live
  rw [status] at out
  refine ⟨_, same.local (bs := bs) h (by decide : 55 < 56), ?_⟩
  cases bs with
  | nil => exact out
  | cons y ys =>
    rw [fixed_span, if_pos (by simp)]
    exact ⟨out, rest⟩

theorem Schnorr.run (code : Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+183) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 12 = v 12)
    (scan : w 8 ≠ 0) :
    OperandStep text domain s v pc p len m (Wire.fixed 2 bs) := by
  obtain ⟨u, _, live, status, back, rest, flag, _, saved⟩ := code.firstByte leaf hit frame h input rd
  have test := code.test u
  cases bs with
  | nil =>
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    have out := exit_.packed (back.then_tail leaf.toImage (by decide) test) live
    rw [zero] at out
    exact ⟨a, same, out⟩
  | cons x xs =>
    have one : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact code.finish leaf exit_ (back.then_tail leaf.toImage (by decide) test) live h rest
      (same.local h (by decide)) saved
      (fun eq => scan (flag.symm.trans eq)) x

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Effect
