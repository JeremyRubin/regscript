import ZstdSequenceWire
import Zstd.Build.First

/-! Locate the first compressed table directly in a block with raw
    or repeated literals. Its input starts immediately after the mode
    byte, including for two- and three-byte sequence counts. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def directExtra (head : Byte) :=
  if head.toNat < 128 then 0 else if head.toNat = 255 then 2 else 1

def directTail (head : Byte) (tail : List Byte) : ByteArray :=
  ⟨((tail.drop (directExtra head + 1)).map UInt8.ofBitVec).toArray⟩

variable {w : Registers} {m : RAM} {head mode : Byte} {tail data : List Byte}
  {f : RunForm} {n tag : Nat}

private theorem directBody (extra : countExtra w m = directExtra head)
    (len : w 12 = used w m+1+tail.length)
    (read : ∀ i x, tail[i]? = some x → (m (w 11+(used w m+1 + i))).toNat = x.toNat) :
    llInput w m = directTail head tail := by
  have size : symbolLeft w m = tail.length - (directExtra head + 1) := by
    rw [symbolLeft,modeIndex,extra]
    omega
  apply ByteArray.ext
  apply Array.ext
  · simp [llInput,directTail,size]
  intro i inside _
  simp [llInput,size] at inside
  have room : directExtra head + 1 + i < tail.length := by omega
  simp only [llInput,directTail,Array.getElem_ofFn,List.getElem_toArray,List.getElem_map,
    List.getElem_drop]
  apply UInt8.toNat_inj.mp
  rw [show symbolPtr w m + i = w 11+(used w m+1 + (directExtra head + 1 + i)) by
    rw [symbolPtr,modeIndex,extra]; omega]
  exact read _ _ (List.getElem?_eq_getElem room)

private theorem directValid (first : sequenceByte w m = head.toNat)
    (read : ∀ i x, tail[i]? = some x → readLE m 1 (w 11+(used w m+1 + i)) = x.toNat)
    (good : ¬badSequence (matchRoom w m) head tail) :
    sequenceCount w m ≠ 0 ∧ sequenceCount w m ≤ matchRoom w m/3 ∧ modeByte w m%4 = 0 := by
  unfold badSequence at good
  unfold sequenceCount modeByte modeIndex countExtra
  rw [first]
  by_cases short : head.toNat < 128
  · rw [if_pos short] at good
    rw [if_pos short,if_pos short]
    cases tail with
    | nil => exact (good trivial).elim
    | cons b bs =>
      rw [read 0 b rfl]
      simpa [badModes] using good
  rw [if_neg short] at good
  rw [if_neg short,if_neg short]
  by_cases wide : head.toNat = 255
  · rw [if_pos wide] at good
    rw [if_pos wide,if_pos wide]
    match tail with
    | [] | [_] | [_,_] => exact (good trivial).elim
    | lo::hi::b::bs =>
      rw [read 2 b rfl,show readLE m 1 (w 11+(used w m+1)) = lo.toNat from read 0 lo rfl,
        show readLE m 1 (w 11+(used w m+2)) = hi.toNat from read 1 hi rfl]
      simpa [badModes] using good
  rw [if_neg wide] at good
  rw [if_neg wide,if_neg wide]
  match tail with
  | [] | [_] => exact (good trivial).elim
  | lo::b::bs =>
    rw [read 1 b rfl,show readLE m 1 (w 11+(used w m+1)) = lo.toNat from read 0 lo rfl]
    simpa [badModes] using good

theorem directInput (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (backed : ∀ i x, (f.header tag n ++ (data ++ head::tail))[i]? = some x →
      (m (w 11 + i)).toNat = x.toNat)
    (len : w 12 = (f.header tag n ++ (data ++ head::tail)).length)
    (many : head.toNat ≠ 0) (present : tail[directExtra head]? = some mode) :
    kind (byte w m) ≤ 1 ∧ literalCount w m = n ∧ used w m < w 12 ∧ sequenceByte w m ≠ 0 ∧
    modeIndex w m < w 12 ∧ modeByte w m = mode.toNat ∧ llInput w m = directTail head tail ∧
    (¬badSequence (w 14-n) head tail →
      sequenceCount w m ≠ 0 ∧ sequenceCount w m ≤ matchRoom w m/3 ∧ modeByte w m%4 = 0) := by
  obtain ⟨kindEq,header,count⟩ := headerAt plain fits backed
  have base : used w m = (f.header tag n).length+data.length := by
    rw [used,header,cost,kindEq,count,RunForm.headerLength,payload]
  have rest : w 12 = used w m+1+tail.length := by
    rw [base,len,List.length_append,List.length_append,List.length_cons]
    omega
  have source (i : Nat) (x : Byte) (mem : (head::tail)[i]? = some x) :
      (m (w 11+(used w m + i))).toNat = x.toNat := by
    apply backed
    rw [base,Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact mem
  have first : sequenceByte w m = head.toNat := by
    rw [sequenceByte,readLE,show (m (w 11+used w m)).toNat = head.toNat from source 0 head rfl]
    simp [readLE]
  have extra : countExtra w m = directExtra head := by rw [countExtra,first,directExtra]
  have bytes (i : Nat) (x : Byte) (mem : tail[i]? = some x) :
      (m (w 11+(used w m+1 + i))).toNat = x.toNat := by
    rw [show used w m+1 + i = used w m+(i+1) by omega]
    exact source (i+1) x mem
  have read (i : Nat) (x : Byte) (mem : tail[i]? = some x) :
      readLE m 1 (w 11+(used w m+1 + i)) = x.toNat := by
    simp [readLE,bytes i x mem]
  have inside := (List.getElem?_eq_some_iff.mp present).choose
  refine ⟨kindEq ▸ plain,count,by omega,by rw [first]; exact many,?_,?_,
    directBody extra rest bytes,?_⟩
  · rw [modeIndex,extra]; omega
  · rw [modeByte,modeIndex,extra]; exact read _ _ present
  intro good
  exact directValid first read (by rw [matchRoom,count]; exact good)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
