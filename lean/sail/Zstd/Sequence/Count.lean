import Zstd.Build.DirectInput

/-! Interpret the count prefix independently of the frame's RAM.
    The mode byte follows all required extension bytes. If an extension
    is absent the sequence header fails before the count can be used. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def directCount (head : Byte) (tail : List Byte) : Nat :=
  if head.toNat < 128 then head.toNat
  else if head.toNat = 255 then
    match tail with
    | lo::hi::_ => 32512 + hi.toNat*256 + lo.toNat
    | _ => 0
  else
    match tail with
    | lo::_ => (head.toNat-128)*256 + lo.toNat
    | [] => 0

variable {w : Registers} {m : RAM} {head mode : Byte} {tail data : List Byte}
  {f : RunForm} {n tag : Nat}

theorem directCountAt (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (backed : ∀ i x, (f.header tag n ++ (data ++ head::tail))[i]? = some x →
      (m (w 11 + i)).toNat = x.toNat)
    (len : w 12 = (f.header tag n ++ (data ++ head::tail)).length)
    (many : head.toNat ≠ 0) (present : tail[directExtra head]? = some mode) :
    sequenceCount w m = directCount head tail := by
  have count := (directInput plain fits payload backed len many present).2.1
  obtain ⟨kindEq,header,_⟩ := headerAt plain fits backed
  have base : used w m = (f.header tag n).length+data.length := by
    rw [used,header,cost,kindEq,count,RunForm.headerLength,payload]
  have read (i : Nat) (x : Byte) (mem : (head::tail)[i]? = some x) :
      readLE m 1 (w 11+(used w m + i)) = x.toNat := by
    have ix : (f.header tag n ++ (data ++ head::tail))[used w m + i]? = some x := by
      rw [base,Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact mem
    simp [readLE,backed _ _ ix]
  have first : sequenceByte w m = head.toNat := read 0 head rfl
  rw [sequenceCount,first,directCount.eq_def]
  unfold directExtra at present
  by_cases small : head.toNat < 128
  · rw [if_pos small,if_pos small]
  rw [if_neg small] at present
  rw [if_neg small,if_neg small]
  by_cases wide : head.toNat = 255
  · rw [if_pos wide] at present
    rw [if_pos wide,if_pos wide]
    match tail with
    | [] | [_] => contradiction
    | lo::hi::_ => rw [read 1 lo rfl,read 2 hi rfl]
  rw [if_neg wide] at present
  rw [if_neg wide,if_neg wide]
  match tail with
  | [] => contradiction
  | lo::_ => rw [read 1 lo rfl]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
