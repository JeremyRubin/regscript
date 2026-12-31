import ExecExtensionTrimMath

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}



private theorem addSmall {x y : Nat} (small : x+y < 2^31) : rv.addWord x y = x+y := by
  change sx 32 ((x+y) % 2^32) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  exact if_pos small

private theorem subSmall {x y : Nat} (small : x < 2^31) (ok : y ≤ x) : rv.subWord x y = x-y := by
  change sx 32 ((x+2^64-y) % 2^32) = _
  rw [show (x+2^64-y) % 2^32 = x-y by omega]
  exact if_pos (by omega)

theorem Valid.resultFields (h : Valid first cap count front back)
    (n : w 14 = count) (f : w 13 = front) (b : w 10 = back) :
    let t := result rv w first cap
    t 10 = 1 ∧ t 11 = cap ∧ t 12 = back+front ∧ t 13 = first+front ∧
    t 14 = count-front-back ∧ t 15 = count ∧ t 16 = back+front ∧ t 18 = w 18 := by
  have fields (op : Alu) :
      let t := result op w first cap
      t 10 = op.plus 0 1 ∧ t 11 = op.signed 32 cap ∧ t 12 = op.addWord (w 10) (w 13) ∧
      t 13 = op.addWord (op.signed 32 first) (w 13) ∧
      t 14 = op.subWord (w 14) (op.addWord (w 10) (w 13)) ∧
      t 15 = op.addWord (w 14) 0 ∧ t 16 = op.addWord (w 10) (w 13) ∧ t 18 = w 18 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := fields rv
  dsimp only
  rw [ra,rb,rc,rd,re,rf,rg,rh,b,n,f]
  have := h.pos
  have := h.live
  have := h.limit
  have := h.pre
  have := h.post
  have sign (k : Nat) (ok : k < 2^31) : rv.signed 32 k = k := if_pos ok
  rw [sign first (by omega),sign cap (by omega),
    addSmall (x := back) (y := front) (by omega),
    addSmall (x := first) (y := front) (by omega),
    addSmall (x := count) (y := 0) (by omega),
    subSmall (x := count) (y := back+front) (by omega) (by omega)]
  exact ⟨rfl,rfl,rfl,rfl,by omega,rfl,rfl,rfl⟩

theorem Valid.wrapped (h : Valid first cap count front back)
    (n : w 15 = count) (sum : w 12 = back+front) (pos : w 13 = first+front) (capacity : w 11 = cap)
    (wraps : count = back+front ∨ cap ≤ first+front) :
    rv.low (wrap rv w 12) = keptStart first cap front (count-front-back) := by
  have fields (op : Alu) : wrap op w 12 =
      op.mask (op.plus (op.ltU (op.xor (w 15) (w 12)) 1) (2^64-1))
        (op.subWord (w 13) (w 11)) := rfl
  have := h.pos
  have := h.live
  have := h.limit
  have := h.pre
  have := h.post
  rw [fields,n,sum,pos,capacity]
  by_cases empty : count = back+front
  · have zero (x : Nat) : rv.low (rv.mask (rv.plus (rv.ltU 0 1) (2^64-1)) x) = 0 := by
      rw [show rv.plus (rv.ltU 0 1) (2^64-1) = 0 by decide]
      exact congrArg (fun k => k % 2^32) (Nat.zero_and x)
    rw [keptStart, if_pos (show count-front-back = 0 by omega), empty,
      show rv.xor (back+front) (back+front) = 0 from Nat.xor_self _, zero]
  have ne : rv.xor count (back+front) ≠ 0 := by
    intro eq
    have same := congrArg (fun x => x ^^^ (back+front)) eq
    change (count ^^^ (back+front)) ^^^ (back+front) = 0 ^^^ (back+front) at same
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at same
    contradiction
  have test : rv.ltU (rv.xor count (back+front)) 1 = 0 := by
    change (if rv.xor count (back+front) < 1 then 1 else 0) = 0
    rw [if_neg (by omega)]
  have delta : rv.subWord (first+front) cap = first+front-cap :=
    subSmall (by omega) (by omega)
  rw [test,delta,keptStart, if_neg (by omega), Deque.index, if_neg (by omega)]
  have mask (x : Nat) (small : x < 2^32) : rv.low (rv.mask (rv.plus 0 (2^64-1)) x) = x := by
    rw [show rv.plus 0 (2^64-1) = 2^64-1 by decide]
    change ((2^64-1) &&& x) % 2^32 = x
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow (show x < 2^64 by omega),Nat.mod_eq_of_lt small]
  exact mask _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
