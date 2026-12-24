import InputPrefix
import InputPrefixCode

/-! Only the first item pointer load depends on a nonzero stream length.
  The CompactSize branch first selects 3 or 5 bytes, then overrides that
  choice for lengths below 253. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

def Scratch (r w : Registers) : Prop :=
  ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 17 → w i = r i

theorem Scratch.trans (a : Scratch r w) (b : Scratch w t) : Scratch r t :=
  fun i x y z => (b i x y z).trans (a i x y z)

theorem Scratch.put5 (h : Scratch r w) (v : Nat) : Scratch r (put w 5 v) := by
  intro i x y z
  rw [put, if_neg x, h i x y z]

theorem PrefixCode.readStream (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+17) w m)
    (item : WitnessItem domain m (w 12) stream len) (bound : len ≤ 4000000) :
    ∃ n t, Link.AtPC text domain s n (start+24) t m ∧ Scratch w t ∧ t 17 = len := by
  have := item.room
  have loaded : Link.AtPC text domain s (fuel+4) (start+21) (streamRegs rv w len) m := by
    apply hit.then_segment image (by decide)
    rw [code.stream, show rv.plus (w 12) 8 = w 12+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.length ?_
    dsimp only
    have ok : ¬ streamRegs rv w len 5 < len := Nat.not_lt.mpr bound
    rw [if_neg ok]
    exact Link.Reaches.tail _ _ _ _
  have keep : Scratch w (streamRegs rv w len) := by
    intro i x y z
    simp only [streamRegs, put, x, z, ↓reduceIte]
  have branch := code.empty rv (streamRegs rv w len)
  rw [show streamRegs rv w len 17 = len from rfl] at branch
  by_cases empty : len = 0
  · rw [if_pos empty] at branch
    exact ⟨_, _, loaded.then_tail image (by decide) branch, keep, rfl⟩
  rw [if_neg empty] at branch
  have next := loaded.then_tail image (by decide) branch
  refine ⟨fuel+7, _, ?_, keep.put5 stream, rfl⟩
  apply next.then_segment image (k := 2) (by decide)
  rw [code.data, show rv.plus (streamRegs rv w len 12) 0 = w 12 from
    Nat.mod_eq_of_lt (by omega : w 12 < 2^64)]
  refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.data ?_
  rw [if_neg (item.live empty)]
  exact Link.Reaches.tail _ _ _ _

private theorem wide (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+24) w m)
    (length : w 17 = len) :
    ∃ n t, Link.AtPC text domain s n (start+29) t m ∧ Scratch w t ∧ t 17 = len ∧
      t 5 = (if len ≤ 65535 then 3 else 5) := by
  have branch := code.high rv w
  dsimp only at branch
  let t := put w 5 (rv.right (w 17) 16)
  have test : t 5 = 0 ↔ len ≤ 65535 := by
    change w 17 >>> 16 = 0 ↔ _
    rw [length, Nat.shiftRight_eq_div_pow]
    omega
  have same : Scratch w t := by intro i x y z; rw [show t i = w i from if_neg x]
  by_cases small : len ≤ 65535
  · rw [if_pos (test.mpr small)] at branch
    have next := hit.then_tail image (by decide) branch
    rw [if_pos small]
    exact ⟨_, _, next.then_tail image (by decide) (code.three rv _), same.put5 _, length, rfl⟩
  rw [if_neg (mt test.mp small)] at branch
  have next := hit.then_tail image (by decide) branch
  rw [if_neg small]
  exact ⟨_, _, next.then_tail image (by decide) (code.five rv _), same.put5 _, length, rfl⟩

theorem PrefixCode.compact (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+24) w m)
    (length : w 17 = len) :
    ∃ n t, Link.AtPC text domain s n (start+32) t m ∧ Scratch w t ∧ t 17 + t 5 = itemSize len := by
  obtain ⟨_, t, next, same, count, width⟩ := wide code image hit length
  let u := put t 6 (rv.plus 0 253)
  have kept : Scratch w u := by
    intro i x y z
    exact (show u i = t i from if_neg y).trans (same i x y z)
  have branch := code.low rv t
  dsimp only at branch
  rw [count, show put t 6 (rv.plus 0 253) 6 = 253 from rfl] at branch
  by_cases small : len < 253
  · rw [if_neg (Nat.not_le.mpr small)] at branch
    have first := next.then_tail image (by decide) branch
    refine ⟨_, _, first.then_tail image (by decide) (code.one rv _), kept.put5 _, ?_⟩
    change t 17 + 1 = _
    rw [count, itemSize, if_pos small]
  rw [if_pos (Nat.le_of_not_lt small)] at branch
  refine ⟨_, _, next.then_tail image (by decide) branch, kept, ?_⟩
  change t 17 + t 5 = _
  rw [count, width, itemSize, if_neg small]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
