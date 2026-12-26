import InputWitnessSize
import InputWitnessStack
import InputPrefixRejectSizes

/-! The size cap applies to the bytes sent on the wire. The caller
  arguments and the loaded callback survive into the descriptor loop. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}
variable {callback wireSize : Nat}

/-- These argument registers survive through the descriptor loop. -/
structure WitnessArgs (caller w : Registers) (callback : Nat) : Prop where
  workspace : w 10 = caller 10
  verifier : w 11 = caller 11
  items : w 12 = caller 12
  count : w 13 = caller 13
  pool : w 15 = caller 15
  output : w 16 = caller 16
  auth : w 28 = callback

theorem WitnessArgs.keep (args : WitnessArgs caller w callback)
    (same : ∀ i ∈ [10,11,12,13,15,16,28], t i = w i) : WitnessArgs caller t callback :=
  ⟨(same 10 (by decide)).trans args.workspace, (same 11 (by decide)).trans args.verifier,
    (same 12 (by decide)).trans args.items, (same 13 (by decide)).trans args.count,
    (same 15 (by decide)).trans args.pool, (same 16 (by decide)).trans args.output,
    (same 28 (by decide)).trans args.auth⟩

def subtotalRegs (w : Registers) (n : Nat) := counted rv (sized w n)

theorem PrefixRegs.subtotal (args : PrefixRegs caller w len callback wireSize)
    (bounded : 1 + itemSize len ≤ 4000000) (sent : wireSize ≤ 4000000) :
    subtotalRegs w wireSize 29 = 1 + itemSize len + itemSize wireSize := by
  let width := if wireSize < 253 then 1 else if wireSize ≤ 65535 then 3 else 5
  have widthBound : width ≤ 5 := by unfold width; split <;> first | decide | split <;> decide
  have reg (op : Alu) (v : Registers) :
      counted op v 29 = op.plus (op.plus (v 5) (v 17)) (v 29) := rfl
  rw [subtotalRegs, reg]
  change ((w 5 + w 17) % 2^64 + width) % 2^64 = 1 + itemSize len + (wireSize + width)
  rw [args.wireSize, args.partial, Nat.mod_eq_of_lt (by omega : wireSize + (1 + itemSize len) < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem countKept (args : PrefixRegs caller w len callback wireSize) (n : Nat) (op : Alu) :
    Preserved caller (counted op (sized w n)) := by
  intro i quiet
  have temp : i ≠ 14 ∧ i ≠ 29 ∧ i ≠ 17 ∧ i ≠ 7 := by simp [volatile] at quiet; omega
  simp only [counted, sized, put, temp, ↓reduceIte]
  exact args.kept i quiet

private theorem countArgs (args : PrefixRegs caller w len callback wireSize) (n : Nat) (op : Alu) :
    let v := counted op (sized w n)
    let u := pushed op v
    WitnessArgs caller u callback ∧ u 7 = 0x3d1000 ∧ u 14 = v 14 ∧ u 29 = v 29 :=
  ⟨⟨args.workspace, args.verifier, args.items, args.count, args.pool, args.output, args.auth⟩,
    rfl, rfl, rfl⟩

theorem CountCode.run (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+47) w m)
    (args : PrefixRegs caller w len callback wireSize) (fits : ∀ i, caller i < 2^64)
    (link : caller 1 = address pc) (stack : Mapped domain 464 base)
    (top : base+464 = caller 2)
    (bounded : 1 + itemSize len ≤ 4000000) (sent : wireSize ≤ 4000000) :
    let v := subtotalRegs w wireSize
    let total := 1 + itemSize len + itemSize wireSize
    if 4000000 < total then PrefixFailure text domain s start caller m
    else
      let a := spillRAM m base v
      let u := pushed rv v
      Stack domain base caller pc a ∧ Fixed base caller u ∧ WitnessArgs caller u callback ∧
        u 7 = 0x3d1000 ∧ u 14 = 4000000 ∧ u 29 = total ∧
        ∃ k, Link.AtPC text domain s k (start+63) u a := by
  obtain ⟨_, pos⟩ := code.size image hit args.wireSize
  have kept := countKept args wireSize rv
  have cost := args.subtotal bounded sent
  have reg (op : Alu) (v : Registers) :
      counted op v 14 = op.plus 0x3d1000 (2^64-1792) := rfl
  have cap : subtotalRegs w wireSize 14 = 4000000 :=
    (reg rv _).trans (by decide +kernel)
  have branch := code.total rv (sized w wireSize)
  dsimp only at branch
  unfold subtotalRegs at cap cost
  rw [cap, cost] at branch
  dsimp only
  split at branch
  · rename_i high
    rw [if_pos high]
    exact ⟨_, _, pos.then_tail image (by decide) branch, kept⟩
  rename_i low
  rw [if_neg low]
  obtain ⟨pushedPC, saved, fixed⟩ :=
    code.push image (pos.then_tail image (by decide) branch) kept fits link stack top
  obtain ⟨args', high, cap', cost'⟩ := countArgs args wireSize rv
  exact ⟨saved, fixed, args', high, cap'.trans cap, cost'.trans cost, _, pushedPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
