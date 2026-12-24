import WalkLoopBytes

/-! Compose the nesting limit, ordinal, length and body range checks.
  Keep the RAM after short reads separate from the parsed frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Prefix where
  last : UInt8
  width : UInt8
  rest : List UInt8

def readLoop : List UInt8 → Option Prefix
  | last :: width :: rest =>
    if width.toNat ≤ rest.length then some ⟨last, width, rest⟩ else none
  | _ => none

def Prefix.frame (x : Prefix) : Wire.Frame :=
  .loop x.last (x.rest.take x.width.toNat) (x.rest.drop x.width.toNat)

theorem readLoop_wire (bs : List UInt8) :
    Wire.frame 0x50 bs = (readLoop bs).map Prefix.frame := by
  match bs with
  | [] | [_] => rfl
  | last :: width :: rest =>
    by_cases fits : width.toNat ≤ rest.length
    · simp [Wire.frame, Wire.span, readLoop, fits, Prefix.frame, Nat.min_eq_left fits]
      <;> rfl
    have ne : min width.toNat rest.length ≠ width.toNat := by omega
    simp [Wire.frame, Wire.span, readLoop, ne, fits]

theorem readLoop_release (dir : ReleaseControl.Directory) (current : Option Nat)
    (loops : Nat) (bs : List UInt8) :
    ReleaseControl.frame dir current loops 0x50 bs =
      ((readLoop bs).map Prefix.frame).map ReleaseControl.Frame.ordinary := by
  rw [← readLoop_wire]
  change (do pure (ReleaseControl.Frame.ordinary (← Wire.frame 0x50 bs))) = _
  cases Wire.frame 0x50 bs <;> rfl

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader fuel loops d : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {last width : UInt8} {x : Prefix}

def loopRAM (v : Registers) (len : Nat) (bs : List UInt8) (m : RAM) :=
  localByte v len 8 bs.tail (localByte v len 24 bs m)

structure Body (domain : Nat → Prop) (v : Registers) (pc p len : Nat) (x : Prefix)
    (w : Registers) (m : RAM) : Prop where
  frame : Frame domain v pc w m
  regs : LoopRegs v w
  rd : w 11 = v 12
  limit : w 12 = len
  pos : w 13 = len-x.rest.length
  width : w 10 = x.width.toNat
  fits : x.width.toNat ≤ x.rest.length
  input : OperandReader (v 12) p len m x.rest
  last : readLE m 1 (base v+24) = x.last.toNat

def ParsedLoop (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (start pc p len : Nat) (v : Registers) (bs : List UInt8) (m : RAM) :=
  match readLoop bs with
  | none => Invalid text domain s v pc (loopRAM v len bs m)
  | some x =>
    ∃ cost t, Body domain v pc p len x t (loopRAM v len bs m) ∧
      Link.AtPC text domain s cost (start+368) t (loopRAM v len bs m)

theorem Caller.lastByte (h : Caller domain v pc p len) :
    readLE (loopRAM v len (last :: width :: bs) m) 1 (base v+24) = last.toNat := by
  have := h.reader
  have := h.top
  have := h.room
  refine (read_same _ _ ?_).trans
    (localByte.value (v := v) (len := len) (m := m) (bs := width::bs) (pos := 24))
  intro i lo hi
  exact localByte.outside (pos := 8) (bs := width::bs) i (by omega) (by omega)

private theorem LoopEntry.measured (loop : LoopEntry text start reader)
    (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (start+135) w (loopRAM v len (last::width::bs) m))
    (frame : Frame domain v pc w (loopRAM v len (last::width::bs) m))
    (regs : LoopRegs v w)
    (input : OperandReader (v 12) p len (loopRAM v len (last::width::bs) m) bs) :
    ParsedLoop text domain s start pc p len v (last::width::bs) m := by
  have step := loop.size (b := width) hit frame regs h input localByte.value
  have live := frame.lengthTest len (len-bs.length) width.toNat
  unfold ParsedLoop
  rw [readLoop]
  by_cases fits : width.toNat ≤ bs.length
  · rw [if_pos fits] at step ⊢
    have arg : rv.plus (w 18) 0 = v 12 := by
      rw [regs.reader]; exact Nat.mod_eq_of_lt (h.fits 12)
    exact ⟨_, _, ⟨live, ⟨regs.machine, regs.scan, regs.reader⟩, arg, rfl, rfl, rfl, fits, input,
      h.lastByte⟩, step⟩
  rw [if_neg fits] at step ⊢
  exact loop.reject step live

private theorem LoopEntry.operands (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+123) w m) (frame : Frame domain v pc w m)
    (machine : w 18 = v 10) (scan : w 9 = v 11) (rd : w 12 = v 12)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs) :
    ParsedLoop text domain s start pc p len v bs m := by
  obtain ⟨u, regs, live, next, tail⟩ := loop.first hit frame machine scan rd h input
  cases bs with
  | nil =>
    rw [if_pos rfl] at next
    exact loop.reject next live
  | cons last rest =>
    rw [if_neg (List.cons_ne_nil _ _)] at next
    obtain ⟨z, kept, again, back, after⟩ := loop.second next live regs h
      (bs := rest) tail
    cases rest with
    | nil =>
      rw [if_pos rfl] at back
      exact loop.reject back again
    | cons width bs =>
      rw [if_neg (List.cons_ne_nil _ _)] at back
      exact loop.measured h back again kept after

theorem repeat_pending (d : Nat) : Pending d 0x50 :=
  ⟨fun _ => by decide, fun _ => by decide⟩

theorem repeat_offset (d : Nat) : offset d 0x50 = 119 := by
  rw [offset, if_pos (.inr rfl)]
  rfl

/-- At the depth limit neither operand has been read. If the depth
allows another loop, failure preserves exactly the bytes consumed. -/
theorem LoopEntry.read (loop : LoopEntry text start reader)
    (hit : AtHandler text domain s start pc v (fetched v p len d 0x50 bs) m (offset d 0x50))
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (count : readLE m 4 (v 12+464) = loops)
    (input : OperandReader (v 12) p len m bs) :
    if 4 ≤ loops then Invalid text domain s v pc m
    else ParsedLoop text domain s start pc p len v bs m := by
  rw [repeat_offset] at hit
  obtain ⟨cost, u, keep, frame, step⟩ := hit
  have rd : u 12 = v 12 := keep 12 (by decide) (by decide) (by decide) (by decide)
  have guard := loop.guard step stack rd count
  split
  · rename_i full
    rw [if_pos full] at guard
    exact loop.reject guard frame.guard
  rename_i valid
  rw [if_neg valid] at guard
  have flag : u 11 = v 11 := keep 11 (by decide) (by decide) (by decide) (by decide)
  have machine : u 18 = v 10 := keep 18 (by decide) (by decide) (by decide) (by decide)
  have mode : rv.plus (u 11) 0 = v 11 := by rw [flag]; exact Nat.mod_eq_of_lt (h.fits 11)
  exact loop.operands guard frame.guard machine mode rd h input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
