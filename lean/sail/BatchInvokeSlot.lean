import BatchInvokeGuard

/-! The first write reserves exactly one return slot. The index
  still refers to the previous count after the increment is stored. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}
variable {loc next depth : Nat}

theorem InCall.write (h : InCall text domain s v w pc d ptr m loc)
    (step : Link.AtPC text domain s fuel next t a) (keep : Fixed w t) (same : t 26 = w 26)
    (safe : ∀ k, k < v 2 → a k = m k) : InCall text domain s v t pc d ptr a next := by
  have top : base v+176 = v 2 := h.state.sp ▸ h.state.frame.top
  exact ⟨⟨_, step⟩, (h.state.move keep).store (fun k inside => safe k (by omega)),
    same.trans h.descriptor⟩

private theorem slotValues (op : Alu) (w : Registers) (table : Nat) :
    let t := callSlot op w table
    Fixed w t ∧ t 26 = w 26 ∧ t 11 = w 11 ∧ t 12 = op.left (w 12) 4 ∧
      t 13 = table ∧ t 14 = op.plus (w 12) 1 :=
  ⟨(((Fixed.refl w).put 13 _ (by decide)).put 14 _ (by decide)).put 12 _
    (by decide), rfl, rfl, rfl, rfl, rfl⟩

theorem CanPush.reserve (ready : CanPush text domain s l v pc d ptr m n depth)
    (run : Invoke text l) (small : n < 255) (pool : d+1876 ≤ 2^64) (apart : v 2 ≤ d)
    (mapped : Mapped domain 8 (d+1856)) (returns : readLE m 8 (d+1856) = table) :
    ∃ t, InCall text domain s v t pc d ptr (storeLE m 4 (d+1848) (n+1)) (l.start+156) ∧
      t 11 = depth ∧ t 12 = 16*n ∧ t 13 = table := by
  obtain ⟨w, h, base, idx, saved⟩ := ready
  obtain ⟨fuel, hit⟩ := h.hit
  obtain ⟨keep, desc, holds, offset, tab, inc⟩ := slotValues rv w table
  rw [idx, show rv.left n 4 = 16*n by simp only [rv, slli, Nat.shiftLeft_eq]; omega] at offset
  rw [idx, show rv.plus n 1 = n+1 from Nat.mod_eq_of_lt (by omega)] at inc
  have step : Link.AtPC text domain s (fuel+4) (l.start+156)
      (callSlot rv w table) (storeLE m 4 (d+1848) (n+1)) := by
    apply hit.then_segment run.image (by decide)
    rw [run.code.increment, base,
      show rv.plus d 1856 = d+1856 from Nat.mod_eq_of_lt (by omega),
      show rv.plus d 1848 = d+1848 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped returns ?_
    dsimp only
    rw [inc, show rv.low (n+1) = n+1 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact ⟨_, h.write step keep desc (fun k lo => store_outside _ _ _ _ _ (by omega)),
    holds.trans saved, offset, tab⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
