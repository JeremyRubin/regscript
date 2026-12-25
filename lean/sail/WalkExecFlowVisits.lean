import WalkExecFlowControl

/-! Rewind up to the last visit or the first rejected visit. The
  continuation receives the file left by all preceding visits. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch Native.Execute

variable {s back : Cpu} {m a z : RAM} {work u : Work} {calls c : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {file final : Register → Bytes} {bs xs : Bytes} {b sel arg ord : UInt8}
  {cost ticks price n left depth : Nat} {out : Option FlowResult}
  {x : Prefix} {branch : BranchPrefix} {yes : Bool}

variable {e : FlowContext}
variable {p q : FlowPost}

theorem flowCharge.zero (out : Option FlowResult) : flowCharge 0 0 out = out := by
  cases out <;> simp [flowCharge]

theorem visitTotal.last (f : Nat → Nat) (n : Nat) :
    visitTotal f 0 (n+1) = visitTotal f 0 n + f n := by
  simp only [visitTotal, List.range'_1_concat, Nat.zero_add, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem FlowLive.rewinds {files : Nat → Register → Bytes} {fees dispatches : Nat → Nat}
    {target skip : Nat}
    (live : FlowLive e (cur.repeatBody x) fs (repeatFrame cur x ids left::frames) (ord.toNat::ids)
      s m work calls (files ord.toNat))
    (positive : x.width.toNat ≠ 0) (bound : target ≤ x.last.toNat)
    (number : ord.toNat + skip = target) (last : ord.toNat + left = x.last.toNat)
    (body : ∀ {t a w c left i}, i < target →
      FlowLive e (cur.repeatBody x) fs (repeatFrame cur x ids left::frames) (i::ids)
        t a w c (files i) →
      FlowRun e t a w c (some ⟨files (i+1), fees i, dispatches i⟩)
        (FlowLive e (cur.bodyEnd x) fs (repeatFrame cur x ids left::frames) (i::ids)))
    (next : ∀ {t a w c},
      FlowLive e (cur.repeatBody x) fs (repeatFrame cur x ids (x.last.toNat-target)::frames)
        (target::ids) t a w c (files target) → FlowRun e t a w c out q) :
    FlowRun e s m work calls
      (flowCharge (visitTotal fees ord.toNat skip) (visitTotal dispatches ord.toNat skip) out) q := by
  induction skip generalizing left s m work calls ord with
  | zero =>
    rw [Nat.add_zero] at number
    rw [number, show left = x.last.toNat-target by omega] at live
    simp only [visitTotal, List.range'_zero, List.map_nil, List.sum_nil, flowCharge.zero]
    exact next live
  | succ skip ih =>
    obtain ⟨left, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show left ≠ 0 by omega)
    rw [visitTotal.succ, visitTotal.succ, ← flowCharge.add]
    apply (body (i := ord.toNat) (by omega) live).bind
    intro t a w c after
    obtain ⟨z, change, resumed⟩ :=
      after.repeatRewind (cur := cur) (x := x) (ord := ord) positive
    have plus : (ord+1).toNat = ord.toNat+1 := by
      have := x.last.toNat_lt
      rw [UInt8.toNat_add, UInt8.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [← plus] at resumed ⊢
    exact (ih (ord := ord+1) resumed (by omega) (by omega)).prepend change

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
