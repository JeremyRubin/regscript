import VerifierFetch
import Zstd.Sequence.DistanceVerifier
import Link.Effects

/-! The resident output can copy only from its existing prefix and
    the pending literal run. A zero distance becomes a sign-extended
    minus one, so the unsigned comparison rejects it as well. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {fuel pos : Nat}

private theorem distanceRegs.values (op : Alu) (w : Registers) (pos : Nat) :
    let r := distanceRegs op (distanceLoad op w 0 pos)
    r 10 = op.signed 32 pos ∧ r 11 = op.addWord (op.signed 32 pos) (w 22) ∧
    r 12 = op.plus 0 0 ∧ r 13 = op.addWord (w 23) (2^64-1) ∧
    ∀ i, i ∉ [10,11,12,13] → r i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [distanceRegs,distanceLoad,put,free,↓reduceIte]

private theorem decrement (x delta : Nat) (small : x < 2^31) (neg : delta = 2^64-1) :
    rv.addWord x delta = (if x = 0 then 2^64-1 else x-1) := by
  change addw x delta = _
  unfold addw sx
  split <;> split <;> omega

theorem zstdDistance (hit : Link.AtPC text domain s fuel (ZstdPC.block+1182) w m)
    (fits : w 8+16 < 2^64) (mapped : Mapped domain 24 (w 8))
    (tape : readLE m 8 (w 8+16) = 0) (used : readLE m 4 (w 8+8) = pos)
    (small : pos+w 22 < 2^31) (bound : w 23 < 2^31) :
    ∃ r, r 10 = pos ∧ r 11 = pos+w 22 ∧ r 12 = 0 ∧
      r 13 = (if w 23 = 0 then 2^64-1 else w 23-1) ∧
      (∀ i, i ∉ [10,11,12,13] → r i = w i) ∧
      Link.AtPC text domain s (fuel+7)
        (if w 23 = 0 ∨ pos+w 22 < w 23 then ZstdPC.block+502 else ZstdPC.block+1214) r m := by
  have code : DistanceCode (loadLinked text 0) ZstdPC.block := zstd_sequence_distance
  let t := distanceLoad rv w 0 pos
  have direct : Link.AtPC text domain s (fuel+3) (ZstdPC.block+1210) t m := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.load,show rv.plus (w 8) 16 = w 8+16 from Nat.mod_eq_of_lt fits,
      show rv.plus (w 8) 8 = w 8+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) tape
      (Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) used
        (Link.Reaches.tail _ _ _ _))
  obtain ⟨position,available,zero,distance,kept⟩ := distanceRegs.values rv w pos
  have low : rv.signed 32 pos = pos := if_pos (by omega : pos < 2^31)
  have add : rv.addWord pos (w 22) = pos+w 22 := by
    change addw _ _ = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos small]
  rw [low] at position available
  rw [add] at available
  rw [decrement _ _ bound rfl] at distance
  refine ⟨_,position,available,zero,distance,kept,?_⟩
  have branch := code.check rv t
  dsimp only [t] at branch
  rw [distance,available] at branch
  by_cases bad : w 23 = 0 ∨ pos+w 22 < w 23
  · rw [if_pos bad]
    rw [if_pos (by split <;> omega)] at branch
    exact direct.then_tail verifier_image (by decide) branch
  rw [if_neg bad]
  rw [if_neg (by split <;> omega)] at branch
  exact direct.then_tail verifier_image (by decide) branch

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
