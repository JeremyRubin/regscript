import WalkLoopMemory

/-! Specialize the native execution step to a REPEAT prefix. The
  wrapper counts and the two debits are visible in the result. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute

def Prefix.enter (x : Prefix) (len : Nat) (fs : List Saved) (ids : List Nat) : State :=
  let stop := x.stop len
  ⟨len-x.rest.length, stop, ⟨len, stop, ids.headD 0, x.width.toNat, x.last.toNat+1⟩ :: fs,
    0 :: ids⟩

def Prefix.pay (x : Prefix) (st : VM.Machine) :=
  {st with work := st.work-1-VM.units x.width.toNat}

def repeatExecution (len : Nat) (fs : List Saved) (ids : List Nat) (bs : List UInt8)
    (st : VM.Machine) : Option (VM.Machine ⊕ (State × VM.Machine)) :=
  if st.work = 0 ∨ 4 ≤ ids.length then none
  else match readLoop bs with
    | none => none
    | some x =>
      if x.width.toNat = 0 ∨ st.work-1 < VM.units x.width.toNat then none
      else some (.inr (x.enter len fs ids, x.pay st))

variable {fs : List Saved} {ids : List Nat} {wire bs : List UInt8} {pos len : Nat}

theorem repeat_execution (ctx : VM.Context) (st : VM.Machine)
    (wireAt : Native.rangeBytes wire pos len = 0x50 :: bs)
    (remaining : (0x50 :: bs : List UInt8).length ≤ len)
    (cursor : len-(0x50 :: bs : List UInt8).length = pos)
    (depth : loops fs = ids.length) :
    executionStep ctx wire (⟨pos, len, fs, ids⟩, st) = repeatExecution len fs ids bs st := by
  simp only [List.length_cons] at remaining cursor
  have active : pos ≠ len := by omega
  unfold executionStep
  change (if pos = len then _ else _) = _
  rw [if_neg active, wireAt]
  simp only [Wire.CHeader.fromAction_eq, readLoop_wire, repeatExecution, VM.Machine.debit, depth]
  by_cases empty : st.work = 0
  · simp [empty]
  rw [if_pos (show 1 ≤ st.work by omega)]
  cases ok : readLoop bs with
  | none => simp
  | some x =>
    obtain ⟨wireEq, fits⟩ := readLoop.some ok
    rw [wireEq, List.length_cons, List.length_cons] at cursor remaining
    have start : pos+3 = len-x.rest.length := by omega
    simp only [Option.map_some, Prefix.frame, List.length_take, Nat.min_eq_left fits, start,
      Prefix.enter, Prefix.stop, Prefix.pay, empty, false_or]
    by_cases full : 4 ≤ ids.length
    · simp [full, show ¬ ids.length < 4 by omega, guard]
    by_cases zero : x.width.toNat = 0
    · simp [full, zero, guard]
    simp [full, show ids.length < 4 by omega, show 0 < x.width.toNat by omega, zero]
    split <;> split <;> first | rfl | omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
