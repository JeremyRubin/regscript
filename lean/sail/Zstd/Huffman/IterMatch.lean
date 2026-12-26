import Zstd.Huffman.IterState

/-! A Huffman match reads from the emitted literal bytes or the prior
    output. It cannot modify a Huffman cursor, its table or the input. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Emit
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {v u : Registers} {z d final : RAM} {cmd : CommandView}
  {pos : Nat} {bytes : ByteArray}

def matched (v u : Registers) (d : RAM) (pos : Nat) (cmd : CommandView) :=
  let p := v 13+pos+cmd.literals
  nativeSchedule.run (CopyMatch.spilled d (sp u) p cmd.distance) p cmd.distance cmd.length

theorem matched.keep (v u : Registers) (d : RAM) (pos : Nat) (dist : 0 < cmd.distance)
    (i : Nat) (stk : i < sp u+32 ∨ sp u+40 ≤ i)
    (out : i < v 13+pos+cmd.literals ∨ v 13+pos+cmd.size ≤ i) :
    matched v u d pos cmd i = d i := by
  unfold CommandView.size at out
  rw [matched,FourHNative.copy_effect _ _ _ _ dist]
  let p := v 13+pos+cmd.literals
  let a := CopyMatch.spilled d (sp u) p cmd.distance
  change (if p ≤ i ∧ i < p+cmd.length then a (p-cmd.distance+(i-p)%cmd.distance) else a i) = _
  rw [if_neg (by unfold p; omega)]
  exact store_outside _ _ _ _ _ stk

theorem matched.changes (lit : LiteralChanges (sp u) (v 13+pos) cmd.literals z d)
    (dist : 0 < cmd.distance) (fits : pos+cmd.size ≤ v 14) :
    CopyChanges v u z (matched v u d pos cmd) := by
  intro i _ stk _ desc out
  rw [matched.keep _ _ _ _ dist i (by omega) (by omega)]
  unfold CommandView.size at fits
  exact lit i stk desc (by omega)

theorem matched.output (lit : LiteralChanges (sp u) (v 13+pos) cmd.literals z d)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (above : sp u+188 ≤ v 13) (written : Appended .empty bytes d (v 13+pos) cmd.literals)
    (same : ∀ i, v 13 ≤ i → final i = matched v u d pos cmd i) :
    Appended .empty bytes final (v 13+pos) cmd.literals ∧ CodedOutput v z final pos cmd bytes := by
  refine ⟨written.same fun i hi => (same _ (by omega)).trans
    (matched.keep _ _ _ _ dist _ (by omega) (by omega)),?_⟩
  intro i hi
  unfold CommandView.size at hi
  have small := Nat.mod_lt (i-(pos+cmd.literals)) dist
  have bound : iterIndex pos cmd i < pos+cmd.literals := by
    unfold iterIndex
    split <;> omega
  let p := v 13+pos+cmd.literals
  let a := CopyMatch.spilled d (sp u) p cmd.distance
  have read : matched v u d pos cmd (v 13 + i) = a (v 13 + iterIndex pos cmd i) := by
    rw [matched,FourHNative.copy_effect _ _ _ _ dist]
    change (if p ≤ v 13 + i ∧ v 13 + i < p+cmd.length then
      a (p-cmd.distance + (v 13 + i-p)%cmd.distance) else a (v 13 + i)) = _
    unfold p iterIndex
    split
    · rw [if_neg (by omega),show v 13 + i-(v 13+pos+cmd.literals) = i-(pos+cmd.literals) by omega]
      congr 1
      omega
    rw [if_pos (by omega)]
  dsimp only
  rw [same _ (by omega),read,show a (v 13 + iterIndex pos cmd i) =
    d (v 13 + iterIndex pos cmd i) from store_outside _ _ _ _ _ (by omega)]
  split
  · rw [lit _ (by omega) (by omega) (by omega)]
  rw [show v 13 + iterIndex pos cmd i = v 13+pos + (iterIndex pos cmd i-pos) by omega]
  simpa using (written.bytes (iterIndex pos cmd i-pos) (by omega)).symm

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
