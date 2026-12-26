import RegScript.Zstd.Sequence.Iteration
import RegScript.Zstd.Sequence.Render

/-! A resident block consumes each sequence as it is decoded. The
    sequence count is the recursion bound, including when a command
    consumes no bits. Only a full window is accepted at the end. -/
namespace RegScript.Zstd.Sequence

open ZstdBounds (sequences block)

def residentLoop (window : Nat) (input : ByteArray) (tables : Tables) (states : States)
    (left : Nat) (lit : Bytes) (used : Nat) (out : Bytes) (room : Nat) (recent : Recent) :
    Nat → Option Bytes
  | 0 => do
    guard (left = 0 ∧ out.size + (lit.size-used) = window)
    return out ++ lit.extract used lit.size
  | k+1 => do
    let cmd ← seqStep seqOps bitRead input tables states left (lit.size-used) room recent k
    let next := used + cmd.step.literals
    let made ← wireCopy none (out ++ lit.extract used next) cmd.step.distance cmd.step.length
    residentLoop window input tables cmd.states cmd.left lit next made
      (room-cmd.step.length) cmd.recent k

variable {input : ByteArray} {tables : Tables} {states : States}
  {left n room count window used : Nat} {recent : Recent} {lit out : Bytes}
  {steps acc : List ZstdBounds.Sequence} {state : SeqState}

private theorem loopLength
    (ok : seqLoop seqOps bitRead input tables states left n room recent acc count =
      some (steps,state)) : steps.length = acc.length + count := by
  induction count generalizing states left n room recent acc with
  | zero =>
    simp [seqLoop,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rfl,_⟩ := ok
    simp
  | succ k ih =>
    simp only [seqLoop,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨cmd,_,tail⟩ := ok
    have len := ih tail
    rw [List.length_cons] at len
    omega

private theorem loopAcc (acc : List ZstdBounds.Sequence) :
    seqLoop seqOps bitRead input tables states left n room recent acc count =
      (seqLoop seqOps bitRead input tables states left n room recent [] count).map
        (fun (steps,final) => (acc.reverse ++ steps,final)) := by
  induction count generalizing states left n room recent acc with
  | zero =>
    by_cases empty : left = 0 <;> simp [seqLoop,guard,empty] <;> rfl
  | succ k ih =>
    rw [seqLoop,seqLoop]
    cases seqStep seqOps bitRead input tables states left n room recent k with
    | none => rfl
    | some cmd =>
      simp only [bind,Option.bind_some]
      rw [ih (cmd.step::acc),ih [cmd.step]]
      simp [Function.comp_def,List.reverse_cons,List.append_assoc]

private def checked (window : Nat) (lit : Bytes) (used : Nat) (out : Bytes) (room : Nat)
    (steps : List ZstdBounds.Sequence) : Option Bytes := do
  let report := sequences window out.size (lit.size-used) room steps steps.length
  guard report.complete
  let result ← render wireCopy none lit out used steps
  guard (out.size + report.written = window)
  return result

private theorem checked_cons {cmd : Command}
    (it : Iteration tables left (lit.size-used) room recent cmd)
    (fits : used ≤ lit.size) (budget : out.size+(lit.size-used)+room ≤ window)
    (rest : List ZstdBounds.Sequence) :
    checked window lit used out room (cmd.step::rest) = (do
      let next := used + cmd.step.literals
      let made ← wireCopy none (out ++ lit.extract used next) cmd.step.distance cmd.step.length
      checked window lit next made (room-cmd.step.length) rest) := by
  have := it.literals
  have := it.length
  have := it.minimum
  have := it.positive
  let buf := out ++ lit.extract used (used + cmd.step.literals)
  have len : buf.size = out.size + cmd.step.literals := by
    simp only [buf,Array.size_append,Array.size_extract]
    omega
  have valid : ¬(cmd.step.literals > lit.size-used ∨ cmd.step.length < 3 ∨
      cmd.step.length > room) := by omega
  by_cases far : out.size+cmd.step.literals < cmd.step.distance
  · have bad : ¬guarded none buf cmd.step.distance cmd.step.length :=
      fun h => (Nat.not_lt.mpr h.2.1) (by omega)
    have fail : wireCopy none buf cmd.step.distance cmd.step.length = none := by
      simp [wireCopy,guard,bad]
    have reject : cmd.step.distance = 0 ∨ cmd.step.distance > out.size + cmd.step.literals ∨
        cmd.step.distance > window := .inr (.inl far)
    simp only [checked,List.length_cons,sequences,if_neg valid,if_pos reject,
      show out ++ lit.extract used (used + cmd.step.literals) = buf from rfl,fail]
    rfl
  obtain ⟨made,copied,size,_⟩ := resident_copy buf cmd.step.distance cmd.step.length
    it.positive (by omega)
  have distance : ¬(cmd.step.distance = 0 ∨ cmd.step.distance > out.size + cmd.step.literals ∨
      cmd.step.distance > window) := by omega
  rw [len,Nat.add_assoc] at size
  simp only [checked,List.length_cons,sequences,if_neg valid,if_neg distance,render,
    show out ++ lit.extract used (used + cmd.step.literals) = buf from rfl,copied,bind,
    Option.bind_some,size,Nat.sub_sub,Nat.add_assoc]

/-- Reordering the request and copy checks does not affect acceptance
    or output. Neither order exposes partial output on failure. -/
private theorem fused (valid : tables.Valid) (indices : states.InRange tables)
    (fits : used ≤ lit.size) (budget : out.size+(lit.size-used)+room ≤ window) :
    residentLoop window input tables states left lit used out room recent count = (do
      let (steps,_) ← seqLoop seqOps bitRead input tables states left (lit.size-used)
        room recent [] count
      checked window lit used out room steps) := by
  induction count generalizing states left used room recent out with
  | zero =>
    by_cases empty : left = 0 <;> by_cases exactSize : out.size+(lit.size-used) = window <;>
      simp [residentLoop,seqLoop,checked,sequences,render,guard,empty,exactSize] <;> rfl
  | succ k ih =>
    simp only [residentLoop,seqLoop,bind,Option.bind_assoc]
    apply Option.bind_congr
    intro cmd read
    have it := iteration valid indices read
    have := it.literals
    have := it.length
    rw [loopAcc [cmd.step],Option.bind_map]
    simp only [Function.comp_def,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,checked_cons it fits budget,bind]
    rw [Option.bind_comm]
    apply Option.bind_congr
    intro made copy
    have width := arrayCopy_size (arrayCopy_eq.symm ▸ copy)
    rw [Array.size_append,Array.size_extract] at width
    rw [ih it.states (by omega) (by omega),Nat.sub_sub]
    rfl

theorem residentLoop_eq {stream : SeqStream} (valid : stream.tables.Valid)
    (indices : stream.states.InRange stream.tables) (live : 0 < stream.count)
    (few : stream.count ≤ (window-lit.size)/3) (fit : lit.size ≤ window) :
    residentLoop window stream.input stream.tables stream.states stream.left lit 0 #[]
      (window-lit.size) recent stream.count = (do
        let (steps,_) ← seqLoop seqOps bitRead stream.input stream.tables stream.states
          stream.left lit.size (window-lit.size) recent [] stream.count
        let report := block window 0 window ⟨lit.size,steps.length,steps⟩
        guard report.complete
        let result ← render wireCopy none lit #[] 0 steps
        guard (report.written = window)
        return result) := by
  rw [fused valid indices (by omega) (by simp; omega)]
  simp only [Nat.sub_zero]
  cases ok : seqLoop seqOps bitRead stream.input stream.tables stream.states stream.left
      lit.size (window-lit.size) recent [] stream.count with
  | none => rfl
  | some pair =>
    obtain ⟨steps,final⟩ := pair
    have length := loopLength ok
    simp only [List.length_nil,Nat.zero_add] at length
    simp only [bind,Option.bind_some,checked,block,Array.size_empty,Nat.sub_zero,Nat.zero_add]
    rw [if_neg (by omega)]

end RegScript.Zstd.Sequence
