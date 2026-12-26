import Zstd.Sequence.MatchStart

/-! In a first match, even overlapping copies repeat a suffix of the
    newly emitted literal run. The bytes can therefore be compared
    directly with the literal payload in the original input. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {domain : Nat → Prop} {v r : Registers} {z : RAM} {cmd : CommandView}
  {f : RunForm} {n tag : Nat} {data : List Byte}

def matchRAM (v r : Registers) (z : RAM) (f : RunForm) (tag : Nat) (cmd : CommandView) :=
  let dst := v 13+cmd.literals
  let a := Block.CopyMatch.spilled (firstRAM v r z f tag cmd) (r 2) dst cmd.distance
  nativeSchedule.run a dst cmd.distance cmd.length

def CommandView.sourceIndex (cmd : CommandView) (i : Nat) :=
  if i < cmd.literals then i else cmd.literals-cmd.distance+(i-cmd.literals)%cmd.distance

def OutputCommand (v : Registers) (a : RAM) (data : List Byte) (tag : Nat) (cmd : CommandView) :=
  ∀ i, i < cmd.literals+cmd.length →
    ∃ b, data[if tag = 0 then cmd.sourceIndex i else 0]? = some b ∧
      (a (v 13 + i)).toNat = b.toNat

theorem matchRAM.output
    (span : Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag)
    (ok : Block.CopyBounds n (v 14) cmd)
    (bytes : OutputLiterals v (firstRAM v r z f tag cmd) data tag cmd.literals) :
    OutputCommand v (matchRAM v r z f tag cmd) data tag cmd := by
  intro i hi
  have := ok.backed
  have := span.target
  have small : (i-cmd.literals)%cmd.distance < cmd.distance := Nat.mod_lt _ ok.distance
  have src : cmd.sourceIndex i < cmd.literals := by
    unfold CommandView.sourceIndex
    split <;> omega
  obtain ⟨b,got,val⟩ := bytes _ src
  refine ⟨b,got,?_⟩
  let p := v 13+cmd.literals
  let a := Block.CopyMatch.spilled (firstRAM v r z f tag cmd) (r 2) p cmd.distance
  have same : a (v 13+cmd.sourceIndex i) = firstRAM v r z f tag cmd (v 13+cmd.sourceIndex i) :=
    store_outside _ _ _ _ _ (by omega)
  have read : matchRAM v r z f tag cmd (v 13 + i) = a (v 13+cmd.sourceIndex i) := by
    rw [matchRAM,FourHNative.copy_effect _ _ _ _ ok.distance]
    change (if p ≤ v 13 + i ∧ v 13 + i < p+cmd.length then
      a (p-cmd.distance + (v 13 + i-p)%cmd.distance) else a (v 13 + i)) = _
    unfold p CommandView.sourceIndex
    split
    · rw [if_neg (by omega),show v 13 + i-(v 13+cmd.literals) = i-cmd.literals by omega]
      congr 1
      omega
    rw [if_pos (by omega)]
  rw [read,same]
  exact val

theorem matchRAM.keep (v r : Registers) (z : RAM) (f : RunForm) (tag : Nat)
    (positive : 0 < cmd.distance) (i : Nat) (stack : i < r 2+32 ∨ r 2+40 ≤ i)
    (outside : i < v 13+cmd.literals ∨ v 13+cmd.literals+cmd.length ≤ i) :
    matchRAM v r z f tag cmd i = firstRAM v r z f tag cmd i := by
  rw [matchRAM,FourHNative.copy_effect _ _ _ _ positive]
  let p := v 13+cmd.literals
  let a := Block.CopyMatch.spilled (firstRAM v r z f tag cmd) (r 2) p cmd.distance
  change (if p ≤ i ∧ i < p+cmd.length then a (p-cmd.distance+(i-p)%cmd.distance) else a i) = _
  rw [if_neg (by unfold p; omega)]
  exact store_outside _ _ _ _ _ stack

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
