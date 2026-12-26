import Zstd.Sequence.Suffix

/-! A match can start in older output and repeat across the newly
    copied literals. Reduce each output byte to one of these two
    sources in the RAM from before the command. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v r : Registers} {z : RAM} {cmd : CommandView}
  {pos src tag : Nat}

def iterRAM (v r : Registers) (z : RAM) (pos src tag : Nat) (cmd : CommandView) :=
  let dst := v 13+pos+cmd.literals
  let a := CopyMatch.spilled (literalRAM r z (v 13+pos) src cmd.literals tag) (r 2) dst cmd.distance
  nativeSchedule.run a dst cmd.distance cmd.length

def iterIndex (pos : Nat) (cmd : CommandView) (i : Nat) :=
  if i < pos+cmd.literals then i
  else pos+cmd.literals-cmd.distance+(i-(pos+cmd.literals))%cmd.distance

def IterOutput (v r : Registers) (z : RAM) (pos src tag : Nat) (cmd : CommandView) : Prop :=
  ∀ i, i < pos+cmd.size →
    let j := iterIndex pos cmd i
    iterRAM v r z pos src tag cmd (v 13 + i) =
      if j < pos then z (v 13 + j) else z (src + if tag = 0 then j-pos else 0)

theorem iterRAM.output (span : LiteralSpan domain r z (v 13) pos cmd.literals src tag)
    (above : r 2+112 ≤ v 13) (positive : 0 < cmd.distance)
    (backed : cmd.distance ≤ pos+cmd.literals) :
    IterOutput v r z pos src tag cmd := by
  intro i hi
  unfold CommandView.size at hi
  have small := Nat.mod_lt (i-(pos+cmd.literals)) positive
  have bound : iterIndex pos cmd i < pos+cmd.literals := by
    unfold iterIndex
    split <;> omega
  let p := v 13+pos+cmd.literals
  let a := CopyMatch.spilled (literalRAM r z (v 13+pos) src cmd.literals tag) (r 2) p cmd.distance
  have same : a (v 13 + iterIndex pos cmd i) =
      literalRAM r z (v 13+pos) src cmd.literals tag (v 13 + iterIndex pos cmd i) :=
    store_outside _ _ _ _ _ (by omega)
  have read : iterRAM v r z pos src tag cmd (v 13 + i) = a (v 13 + iterIndex pos cmd i) := by
    rw [iterRAM,FourHNative.copy_effect _ _ _ _ positive]
    change (if p ≤ v 13 + i ∧ v 13 + i < p+cmd.length then
      a (p-cmd.distance + (v 13 + i-p)%cmd.distance) else a (v 13 + i)) = _
    unfold p iterIndex
    split
    · rw [if_neg (by omega),show v 13 + i-(v 13+pos+cmd.literals) = i-(pos+cmd.literals) by omega]
      congr 1
      omega
    rw [if_pos (by omega)]
  dsimp only
  rw [read,same]
  by_cases old : iterIndex pos cmd i < pos
  · rw [if_pos old]
    exact span.outside _ (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [if_neg old,show v 13 + iterIndex pos cmd i = v 13+pos + (iterIndex pos cmd i-pos) by omega]
  exact span.read _ (by omega)

theorem iterRAM.keep (v r : Registers) (z : RAM) (pos src tag : Nat)
    (positive : 0 < cmd.distance) (i : Nat) (stack : i < r 2+32 ∨ r 2+40 ≤ i)
    (outside : i < v 13+pos+cmd.literals ∨ v 13+pos+cmd.literals+cmd.length ≤ i) :
    iterRAM v r z pos src tag cmd i = literalRAM r z (v 13+pos) src cmd.literals tag i := by
  rw [iterRAM,FourHNative.copy_effect _ _ _ _ positive]
  let p := v 13+pos+cmd.literals
  let a := CopyMatch.spilled (literalRAM r z (v 13+pos) src cmd.literals tag) (r 2) p cmd.distance
  change (if p ≤ i ∧ i < p+cmd.length then a (p-cmd.distance+(i-p)%cmd.distance) else a i) = _
  rw [if_neg (by unfold p; omega)]
  exact store_outside _ _ _ _ _ stack

theorem iterRAM.outside (span : LiteralSpan domain r z (v 13) pos cmd.literals src tag)
    (positive : 0 < cmd.distance) (i : Nat)
    (spill : i < r 2+8 ∨ r 2+16 ≤ i) (dispatch : i < r 2+24 ∨ r 2+40 ≤ i)
    (pointer : i < r 2+96 ∨ r 2+104 ≤ i) (count : i < r 2+108 ∨ r 2+112 ≤ i)
    (output : i < v 13+pos ∨ v 13+pos+cmd.size ≤ i) :
    iterRAM v r z pos src tag cmd i = z i := by
  unfold CommandView.size at output
  rw [iterRAM.keep _ _ _ _ _ _ positive i (by omega) (by omega)]
  exact span.outside i spill dispatch pointer count (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
