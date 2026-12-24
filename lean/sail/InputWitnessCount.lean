import InputWitnessSize
import InputWitnessStack
import InputPrefix

/-! The size cap applies to the bytes sent on the wire. The caller
  arguments and the loaded callback survive into the descriptor loop. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}
variable {callback : Nat}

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

def subtotalRegs (w : Registers) (n : Nat) := counted rv (sized (pushed rv w) n)

private theorem Fixed.sizeReg (fixed : Fixed base caller w) (n : Nat) :
    Fixed base caller (put w 8 n) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  rw [put, if_neg (show i ≠ 8 by simp [slots] at free; omega)]
  exact fixed.held i quiet ne free

theorem Fixed.subtotal (fixed : Fixed base caller w) (op : Alu) (n : Nat) :
    Fixed base caller (counted op (sized w n)) := by
  unfold counted sized
  refine Fixed.write (Fixed.sizeReg ?_ _) _ _ (by decide)
  iterate 2 refine Fixed.write ?_ _ _ (by decide)
  exact (fixed.write 14 253 (by decide)).sizeReg _

theorem PrefixRegs.subtotal (args : PrefixRegs caller w len callback)
    (bounded : 1 + itemSize len ≤ 4000000) (sent : caller 14 ≤ 4000000) :
    subtotalRegs w (caller 14) 8 = 1 + itemSize len + itemSize (caller 14) := by
  let width := if caller 14 < 253 then 1 else if caller 14 ≤ 65535 then 3 else 5
  have widthBound : width ≤ 5 := by unfold width; split <;> first | decide | split <;> decide
  have reg (op : Alu) (v : Registers) :
      counted op v 8 = op.plus (op.plus (v 5) (v 17)) (v 8) := rfl
  rw [subtotalRegs, reg]
  change ((w 5 + w 17) % 2^64 + width) % 2^64 = 1 + itemSize len + (caller 14 + width)
  rw [args.wireSize, args.partial, Nat.mod_eq_of_lt (by omega : caller 14 + (1 + itemSize len) < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem CountCode.run (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+50) w m)
    (args : PrefixRegs caller w len callback) (fits : ∀ i, caller i < 2^64)
    (link : caller 1 = address pc) (stack : Mapped domain 496 base)
    (top : base+496 = caller 2)
    (bounded : 1 + itemSize len ≤ 4000000) (sent : caller 14 ≤ 4000000) :
    let v := subtotalRegs w (caller 14)
    let total := 1 + itemSize len + itemSize (caller 14)
    let a := spillRAM m base w
    Stack domain base caller pc a ∧ Fixed base caller v ∧ WitnessArgs caller v callback ∧
      v 7 = 0x3d1000 ∧ v 14 = 4000000 ∧ v 8 = total ∧
      ∃ k, Link.AtPC text domain s k (if 4000000 < total then start+261 else start+71) v a := by
  obtain ⟨pushedPC, saved, fixed⟩ := code.push image hit args.kept fits link stack top
  obtain ⟨_, pos⟩ := code.size image pushedPC (show pushed rv w 5 = caller 14 from args.wireSize)
  have cost := args.subtotal bounded sent
  have reg (op : Alu) (v : Registers) :
      counted op v 14 = op.plus 0x3d1000 (2^64-1792) := rfl
  have cap : subtotalRegs w (caller 14) 14 = 4000000 :=
    (reg rv _).trans (by decide +kernel)
  refine ⟨saved, fixed.subtotal rv _, ⟨args.workspace, args.verifier, args.items, args.count,
    args.pool, args.output, args.auth⟩, rfl, cap, cost, ?_⟩
  have branch := code.total rv (sized (pushed rv w) (caller 14))
  dsimp only at branch
  unfold subtotalRegs at cap cost
  rw [cap, cost] at branch
  split at branch
  · rename_i high
    rw [if_pos high]
    exact ⟨_, pos.then_tail image (by decide) branch⟩
  rename_i low
  rw [if_neg low]
  exact ⟨_, pos.then_tail image (by decide) branch⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
