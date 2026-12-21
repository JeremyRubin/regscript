import RegScript.RV.Reserve.Item

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def advanced (s : Registers) (flag left mask cost total ptr : Nat) :=
  put (put (put (put (put (put s 15 flag) 12 left) 15 mask) 11 cost) 8 total) 9 ptr

private theorem add_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+7) 34 s =
      let flag := a.ltU (s 8) (s 20)
      let left := a.plus (s 12) (2^64-1)
      let mask := a.subWord 0 flag
      let cost := a.mask mask (s 11)
      let total := a.addWord (s 8) cost
      let t := advanced s flag left mask cost total (a.plus (s 9) 16)
      if left = 0 then execute a code k 96 t else execute a code k 41 t := by rfl

private theorem masked {acc cost : Nat} (small : cost ≤ blockLimit+164) :
    rv.mask (rv.subWord 0 (rv.ltU acc (blockLimit+1))) cost =
      if acc ≤ blockLimit then cost else 0 := by
  change rv.mask (rv.subWord 0 (if acc < blockLimit+1 then 1 else 0)) cost = _
  by_cases ok : acc ≤ blockLimit
  · rw [if_pos ok, if_pos (by omega : acc < blockLimit+1)]
    change (2^64-1) &&& cost = cost
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold blockLimit at small; omega)
  rw [if_neg ok, if_neg (by omega : ¬ acc < blockLimit+1)]
  exact Nat.zero_and _

theorem add_bound {acc cost : Nat}
    (bounded : acc ≤ 2*blockLimit+164) (small : cost ≤ blockLimit+164) :
    addCharge acc cost ≤ 2*blockLimit+164 := by
  unfold addCharge
  split <;> omega

private theorem add_correct {acc cost : Nat}
    (bounded : acc ≤ 2*blockLimit+164) (small : cost ≤ blockLimit+164) :
    rv.addWord acc (if acc ≤ blockLimit then cost else 0) = addCharge acc cost := by
  have bound := add_bound bounded small
  change sx 32 ((acc + _)%2^32) = _
  rw [show acc + (if acc ≤ blockLimit then cost else 0) = addCharge acc cost by
    unfold addCharge; split <;> rfl]
  unfold blockLimit at bound
  rw [Nat.mod_eq_of_lt (by omega)]
  exact if_pos (by omega : addCharge acc cost < 2^(32-1))

/-- The word addition cannot wrap, even on the single step that
crosses the cap. Later inputs are still checked, with a zero addend.
The array cursor is dead after the last record. -/
theorem advance {r s : Registers} {f p left acc cost : Nat} {seen : Bool} (k : Nat)
    (loop : Loop r s f p (left+1) acc seen) (count : left+1 < 2^64)
    (space : p+16*(left+1) ≤ 2^64)
    (bounded : acc ≤ 2*blockLimit+164) (charge : s 11 = cost) (small : cost ≤ blockLimit+164) :
    ∃ t, execute rv code (k+7) 34 s = execute rv code k (if left = 0 then 96 else 41) t ∧
      Loop r t f (p+16) left (addCharge acc cost) seen := by
  have step := add_step rv s k
  rw [loop.sum, loop.cut, loop.count, loop.ptr (by omega), charge,
    show rv.plus (left+1) (2^64-1) = left by change (_ + _)%2^64 = _; omega] at step
  dsimp only at step
  rw [masked small, add_correct bounded small] at step
  let flag := rv.ltU acc (blockLimit+1)
  let t := advanced s flag left (rv.subWord 0 flag) (if acc ≤ blockLimit then cost else 0)
    (addCharge acc cost) (rv.plus (p+8) 16)
  refine ⟨t, ?_, ?_, rfl, ?_, loop.block, rfl, loop.ticks, loop.flag, loop.sentinel,
    loop.limit, loop.cut, loop.banks⟩
  · rw [step]
    split <;> rfl
  · unfold t advanced
    repeat first | exact loop.toActive | refine Active.change ?_ (by unfold fixed; omega)
  intro more
  change rv.plus (p+8) 16 = p+16+8
  exact (Nat.mod_eq_of_lt (by omega : p+8+16 < 2^64)).trans (by omega)

end RegScript.RVReserve
