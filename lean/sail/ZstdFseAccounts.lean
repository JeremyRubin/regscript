import ZstdFseTrace

/-! The signed counts passed to build_fse are the initialized prefix
    of the local halfword array. Skips append zeros without changing
    the number of symbols that occupy a table slot. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Accounts (w t : Registers) (a : RAM) (counts : Array Int) : Prop where
  size : counts.size = t 13
  nonzero : (counts.toList.filter (· != 0)).length = t 14
  values : ∀ i, i < t 13 → counts[i]? =
    some (let f := readLE a 2 (sp w+14+2 * i); if f = 65535 then (-1 : Int) else Int.ofNat f)

variable {domain : Nat → Prop} {w t r u v : Registers} {m a : RAM} {counts : Array Int}

theorem Accounts.initial (ready : InitReady w m t) : Accounts w t (initRAM w m) #[] := by
  refine ⟨ready.count.symm, ready.nonzero.symm, ?_⟩
  intro i lt
  rw [ready.count] at lt
  omega

private theorem signedBits (bounds : StoreBounds u) :
    (if frequencyBits (u 23) = 65535 then (-1 : Int) else Int.ofNat (frequencyBits (u 23))) =
      Int.ofNat (u 23)-1 := by
  have := bounds.value
  have := bounds.remaining
  unfold frequencyBits
  by_cases zero : u 23 = 0
  · rw [zero]; rfl
  rw [if_neg zero, if_neg (by omega)]
  change ((u 23-1 : Nat) : Int) = (u 23 : Int)-1
  omega

theorem Accounts.step (acc : Accounts w t a counts) (head : Iteration domain w m t a r u v) :
    Accounts w v (storedFrequency u a)
      ((counts.push (Int.ofNat (u 23)-1)) ++ Array.replicate (v 13 - (t 13+1)) 0) := by
  have := head.progress
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.size_append, Array.size_push, acc.size, Array.size_replicate]
    omega
  · rw [Array.toList_append, Array.toList_push, Array.toList_replicate, List.filter_append,
      List.filter_replicate, List.filter_append, head.nonzero]
    by_cases skip : u 23 = 1
    · simp [skip, acc.nonzero]
    have nz : (u 23 : Int)-1 ≠ 0 := by omega
    simp [nz, skip, acc.nonzero]
  intro i lt
  rw [head.symbol i lt, Array.getElem?_append, Array.size_push, Array.getElem?_push,
    Array.getElem?_replicate, acc.size]
  dsimp only
  by_cases prev : i < t 13
  · rw [if_pos (by omega), if_neg (by omega), if_pos prev]
    exact acc.values i prev
  rw [if_neg prev]
  by_cases here : i = t 13
  · rw [if_pos (by omega), if_pos here, if_pos here, signedBits head.bounds]
  rw [if_neg (by omega), if_pos (by omega), if_neg here]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
