import ZstdSequenceRoom
import ZstdRepeatWire

/-! Characterize malformed nonempty sequence headers directly in terms
  of wire bytes. A missing extension or mode byte is invalid. Only the
  consumed prefix of the suffix contributes to the check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def badModes (room count : Nat) : List Byte → Prop
  | [] => True
  | mode::_ => count = 0 ∨ room/3 < count ∨ mode.toNat%4 ≠ 0

def badSequence (room : Nat) (head : Byte) (tail : List Byte) : Prop :=
  if head.toNat < 128 then badModes room head.toNat tail
  else if head.toNat = 255 then
    match tail with
    | lo::hi::rest => badModes room (32512+hi.toNat*256+lo.toNat) rest
    | _ => True
  else
    match tail with
    | lo::rest => badModes room ((head.toNat-128)*256+lo.toNat) rest
    | [] => True

variable {w : Registers} {m : RAM} {head : Byte} {tail data : List Byte}
  {f : RunForm} {n tag : Nat}

private theorem badAt (first : sequenceByte w m = head.toNat)
    (len : w 12 = used w m+1+tail.length)
    (read : ∀ i x, tail[i]? = some x →
      readLE m 1 (w 11+(used w m+1 + i)) = x.toNat)
    (bad : badSequence (matchRoom w m) head tail) :
    w 12 ≤ modeIndex w m ∨ sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m ∨
      modeByte w m%4 ≠ 0 := by
  unfold badSequence at bad
  unfold modeByte modeIndex countExtra sequenceCount
  rw [first, len]
  by_cases short : head.toNat < 128
  · rw [if_pos short] at bad
    rw [if_pos short, if_pos short]
    cases tail with
    | nil => exact .inl (by simp)
    | cons b bs =>
      rw [read 0 b rfl]
      exact .inr bad
  rw [if_neg short] at bad
  rw [if_neg short, if_neg short]
  by_cases wide : head.toNat = 255
  · rw [if_pos wide] at bad
    rw [if_pos wide, if_pos wide]
    match tail with
    | [] | [_] | [_,_] => exact .inl (by simp)
    | lo::hi::b::bs =>
      rw [read 2 b rfl, show readLE m 1 (w 11+(used w m+1)) = lo.toNat from read 0 lo rfl,
        show readLE m 1 (w 11+(used w m+2)) = hi.toNat from read 1 hi rfl]
      exact .inr bad
  rw [if_neg wide] at bad
  rw [if_neg wide, if_neg wide]
  match tail with
  | [] | [_] => exact .inl (by simp)
  | lo::b::bs =>
    rw [read 1 b rfl, show readLE m 1 (w 11+(used w m+1)) = lo.toNat from read 0 lo rfl]
    exact .inr bad

theorem malformedAt (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (backed : ∀ i x, (f.header tag n ++ (data ++ head::tail))[i]? = some x →
      (m (w 11 + i)).toNat = x.toNat)
    (len : w 12 = (f.header tag n ++ (data ++ head::tail)).length)
    (many : head.toNat ≠ 0) (bad : badSequence (w 14-n) head tail) :
    kind (byte w m) ≤ 1 ∧ literalCount w m = n ∧ used w m < w 12 ∧ sequenceByte w m ≠ 0 ∧
    (w 12 ≤ modeIndex w m ∨ sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m ∨
      modeByte w m%4 ≠ 0) := by
  obtain ⟨mode, header, count⟩ := headerAt plain fits backed
  have base : used w m = (f.header tag n).length+data.length := by
    rw [used, header, cost, mode, count, RunForm.headerLength, payload]
  have rest : w 12 = used w m+1+tail.length := by
    rw [base, len, List.length_append, List.length_append, List.length_cons]
    omega
  have atByte (i : Nat) (x : Byte) (mem : (head::tail)[i]? = some x) :
      readLE m 1 (w 11+(used w m + i)) = x.toNat := by
    have ix : (f.header tag n ++ (data ++ head::tail))[used w m + i]? = some x := by
      rw [base, Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact mem
    rw [readLE, backed _ _ ix]
    simp [readLE]
  have first : sequenceByte w m = head.toNat := atByte 0 head rfl
  refine ⟨mode ▸ plain, count, by omega, by rw [first]; exact many,
    badAt first rest ?_ (by rw [matchRoom, count]; exact bad)⟩
  intro i x mem
  rw [show used w m+1 + i = used w m+(i+1) by omega]
  exact atByte (i+1) x mem

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
