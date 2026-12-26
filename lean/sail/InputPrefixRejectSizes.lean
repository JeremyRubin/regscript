import InputPrefixProgram

/-! Reject a long stream before calculating its physical size. The raw
  length cap makes the subsequent addition safe, even for an arbitrary
  eight-byte length supplied in the descriptor. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

def PrefixFailure (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (start : Nat) (r : Registers) (m : RAM) :=
  ∃ n t, Link.AtPC text domain s n (start+100) t m ∧ Preserved r t

theorem PrefixFailure.before (fail : PrefixFailure text domain s start w m)
    (same : Preserved r w) : PrefixFailure text domain s start r m := by
  obtain ⟨n, t, hit, kept⟩ := fail
  exact ⟨n, t, hit, same.trans kept⟩

theorem Scratch.preserved (same : Scratch r w) : Preserved r w := by
  intro i quiet
  simp [volatile] at quiet
  exact same i (by omega) (by omega) (by omega)

theorem PrefixCode.largeStream (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+17) w m)
    (item : WitnessItem domain m (w 12) stream len)
    (large : ¬ 1 + itemSize len ≤ 4000000) : PrefixFailure text domain s start w m := by
  by_cases cap : len ≤ 4000000
  · obtain ⟨_, u, loaded, same, size⟩ := code.readStream image hit item cap
    obtain ⟨_, t, sized, kept, width⟩ := code.compact image loaded size
    have sum : partialRegs rv t 17 = 1 + itemSize len := by
      have := itemSize.bounds len
      change ((t 17+t 5)%2^64+1)%2^64 = _
      rw [width]
      omega
    have step := code.total rv t
    dsimp only at step
    rw [sum, show partialRegs rv t 6 = 4000000 from rfl, if_pos (Nat.lt_of_not_ge large)] at step
    refine ⟨_, _, sized.then_tail image (by decide) step, (same.trans kept).preserved.trans ?_⟩
    intro i quiet
    have temp : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 17 := by simp [volatile] at quiet; omega
    simp only [partialRegs, put, temp, ↓reduceIte]
  have := item.room
  refine ⟨fuel+4, streamRegs rv w len, ?_, ?_⟩
  · apply hit.then_segment image (k := 4) (by decide)
    rw [code.stream, show rv.plus (w 12) 8 = w 12+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.length ?_
    dsimp only
    rw [show streamRegs rv w len 5 = 4000000 from rfl, if_pos (Nat.lt_of_not_ge cap)]
    exact Link.Reaches.tail _ _ _ _
  intro i quiet
  have temp : i ≠ 5 ∧ i ≠ 17 := by simp [volatile] at quiet; omega
  simp only [streamRegs, put, temp, ↓reduceIte]

theorem PrefixCode.largeProgram (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+37) w m)
    (cap : w 6 = 4000000) (item : WitnessItem domain m (w 12+16) wire bytes)
    (large : ¬ bytes ≤ 4000000) : PrefixFailure text domain s start w m := by
  have := item.room
  refine ⟨fuel+2, _, ?_, Preserved.put_reg w 5 bytes rfl⟩
  apply hit.then_segment image (k := 2) (by decide)
  rw [code.decoded, cap, show rv.plus (w 12) 24 = w 12+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.length ?_
  rw [if_pos (Nat.lt_of_not_ge large)]
  exact Link.Reaches.tail _ _ _ _

theorem PrefixCode.largeWire (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+42) w m)
    (pool : w 15 ≠ 0) (word : w 14 < 2^64) (large : ¬ w 14 ≤ 4000000) :
    PrefixFailure text domain s start w m := by
  have branch := code.pool rv w
  rw [if_neg pool] at branch
  have next := hit.then_tail image (by decide) branch
  have test := code.wire rv w
  dsimp only at test
  have size : wireRegs rv w 5 = w 14 := Nat.mod_eq_of_lt word
  rw [size, show wireRegs rv w 14 = 4000000 from rfl, if_pos (by omega)] at test
  refine ⟨_, _, next.then_tail image (by decide) test, ?_⟩
  intro i quiet
  have temp : i ≠ 5 ∧ i ≠ 14 := by simp [volatile] at quiet; omega
  simp only [wireRegs, put, temp, ↓reduceIte]

theorem PrefixCode.badSizes (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+17) w m)
    (pool : 4000000 < w 14 → w 15 ≠ 0) (word : w 14 < 2^64)
    (first : WitnessItem domain m (w 12) stream len)
    (program : WitnessItem domain m (w 12+16) wire bytes)
    (bad : ¬ (1 + itemSize len ≤ 4000000 ∧ bytes ≤ 4000000 ∧ w 14 ≤ 4000000)) :
    PrefixFailure text domain s start w m := by
  by_cases partialFits : 1 + itemSize len ≤ 4000000
  · obtain ⟨_, u, priced, same, _, cap⟩ := code.price image hit first partialFits
    have second : WitnessItem domain m (u 12+16) wire bytes := by
      rw [same 12 (by decide) (by decide) (by decide)]
      exact program
    by_cases decoded : bytes ≤ 4000000
    · obtain ⟨_, t, checked, other, _⟩ := code.program image priced cap second decoded
      have kept := same.trans other
      have balance := kept 15 (by decide) (by decide) (by decide)
      have wireSize := kept 14 (by decide) (by decide) (by decide)
      have tooLarge : ¬ w 14 ≤ 4000000 := fun small => bad ⟨partialFits, decoded, small⟩
      exact (code.largeWire image checked (by rw [balance]; exact pool (by omega))
        (by rwa [wireSize]) (by rwa [wireSize])).before kept.preserved
    exact (code.largeProgram image priced cap second decoded).before same.preserved
  exact code.largeStream image hit first partialFits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
