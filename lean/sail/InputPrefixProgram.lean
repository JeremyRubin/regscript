import InputPrefixStream

/-! Read the actual decoded program length before replacing it with the
  transmitted length. Empty programs need no pointer load. Only the
  price calculation takes the replacement. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

theorem PrefixCode.price (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+17) w m)
    (item : WitnessItem domain m (w 12) stream len) (bound : 1 + itemSize len ≤ 4000000) :
    ∃ n t, Link.AtPC text domain s n (start+37) t m ∧ Scratch w t ∧
      t 17 = 1 + itemSize len ∧ t 6 = 4000000 := by
  have := itemSize.bounds len
  obtain ⟨_, u, loaded, saved, length⟩ := code.readStream image hit item (by omega)
  obtain ⟨_, t, sized, kept, size⟩ := code.compact image loaded length
  have sum : partialRegs rv t 17 = 1 + itemSize len := by
    change ((t 17+t 5)%2^64+1)%2^64 = _
    rw [size]
    omega
  have same : Scratch t (partialRegs rv t) := by
    intro i x y z
    simp only [partialRegs, put, x, y, z, ↓reduceIte]
  have step := code.total rv t
  dsimp only at step
  rw [sum, show partialRegs rv t 6 = 4000000 from rfl, if_neg (Nat.not_lt.mpr bound)] at step
  exact ⟨_, _, sized.then_tail image (by decide) step, (saved.trans kept).trans same, sum, rfl⟩

theorem PrefixCode.program (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+37) w m)
    (cap : w 6 = 4000000) (item : WitnessItem domain m (w 12+16) wire bytes)
    (bound : bytes ≤ 4000000) :
    ∃ n t, Link.AtPC text domain s n (start+42) t m ∧ Scratch w t ∧ t 17 = w 17 ∧ t 5 = bytes := by
  have := item.room
  let u := put w 5 bytes
  have check : Link.AtPC text domain s (fuel+2) (start+39) u m := by
    apply hit.then_segment image (by decide)
    rw [code.decoded, cap, show rv.plus (w 12) 24 = w 12+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.length ?_
    rw [if_neg (Nat.not_lt.mpr bound)]
    exact Link.Reaches.tail _ _ _ _
  have branch := code.zero rv u
  rw [show u 5 = bytes from rfl] at branch
  by_cases empty : bytes = 0
  · rw [if_pos empty] at branch
    exact ⟨_, _, check.then_tail image (by decide) branch, fun i x _ _ => if_neg x, rfl, rfl⟩
  rw [if_neg empty] at branch
  have next := check.then_tail image (by decide) branch
  refine ⟨fuel+5, put u 6 wire, ?_, ?_, rfl, rfl⟩
  · apply next.then_segment image (k := 2) (by decide)
    rw [code.pointer, show u 12 = w 12 from rfl,
      show rv.plus (w 12) 16 = w 12+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) (by omega)) item.data ?_
    rw [if_neg (item.live empty)]
    exact Link.Reaches.tail _ _ _ _
  intro i x y z
  simp only [u, put, x, y, ↓reduceIte]

theorem PrefixCode.substitute (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+42) w m)
    (pool : w 15 ≠ 0) (bound : w 14 ≤ 4000000) :
    Link.AtPC text domain s (fuel+5) (start+47) (wireRegs rv w) m := by
  have branch := code.pool rv w
  rw [if_neg pool] at branch
  have next := hit.then_tail image (by decide) branch
  have test := code.wire rv w
  dsimp only at test
  have size : wireRegs rv w 5 = w 14 := Nat.mod_eq_of_lt (by omega : w 14 < 2^64)
  rw [size, show wireRegs rv w 14 = 4000000 from rfl, if_neg (Nat.not_lt.mpr bound)] at test
  exact next.then_tail image (by decide) test

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
