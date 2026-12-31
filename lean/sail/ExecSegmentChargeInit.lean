import ExecSegmentChargeExit

/-! Start with an empty local descriptor count. Both entry paths
  debit before inspecting the first selector. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel n : Nat} {work : Work}

def resetCount (route : Route) (v : Registers) (m : RAM) := storeLE m 8 (route.form.base v+route.form.delta) 0

theorem resetCount.same {route : Route} {j : Nat} (outside : j < route.form.base v+route.form.delta ∨ route.form.base v+route.form.delta+8 ≤ j) :
    resetCount route v m j = m j := store_outside _ _ _ _ j (by omega)

def Started (route : Route) (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc start : Nat) (m : RAM) (work : Work) : Prop :=
  if 64 < v 14 ∨ work.remaining.toNat < VM.units (v 14) then
    PolicyOp.Answer text domain s v pc m false
  else if v 14 = 0 then PolicyOp.Answer text domain s v pc
    (storeLE (resetCount route v m) 8 (v 13) 0) true
  else
    let a := resetCount route v (receipt v m (bodyCost work (VM.units (v 14))))
    ∃ n t, Live route domain v t pc a 0 0 ∧ Link.AtPC text domain s n (start+25) t a

theorem ChargeCode.funded {route : Route} (code : ChargeCode (loadLinked text 0) start route)
    (layout : Layout (loadLinked text 0) start route.form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+18) w m)
    (frame : Frame route.form domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (machine : w 8 = v 10) (dest : w 9 = v 13) (count : w route.count = v 14)
    (parts : w route.parts = v 12) (reader : w route.reader = v 11)
    (left : w 10 = rv.signed 32 work.remaining.toNat)
    (price : w 11 = VM.units (v 14)) (funded : VM.units (v 14) ≤ work.remaining.toNat)
    (small : v 14 ≤ 64) (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    Started route text domain s v pc start m work := by
  let t := debit rv w work.spent.toNat
  have kept : Frame route.form domain v t pc m := by
    unfold t debit
    iterate 3 refine Frame.put ?_ _ _ (.inl rfl)
    exact frame
  have := frame.stack.top route.form
  have := route.form.bounds
  have := frame.stack.fits 2
  obtain ⟨used, balance, signed⟩ := debit.fields w left price funded
  have next : Link.AtPC text domain s (fuel+7) (if v 14 = 0 then start+route.form.zero else start+25) t
      (resetCount route v (receipt v m (bodyCost work (VM.units (v 14))))) := by
    have := data.room
    apply hit.then_segment image (by decide)
    rw [code.collect, machine, frame.sp,
      show rv.plus (route.form.base v) route.form.delta = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega), count]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.spent ?_
    refine Link.Reaches.store used (Link.Reaches.store balance (Link.Reaches.store rfl ?_))
    split <;> exact .tail _ _ _ _
  unfold Started
  rw [if_neg (show ¬(64 < v 14 ∨ work.remaining.toNat < VM.units (v 14)) by omega)]
  split
  · rename_i zero
    rw [if_pos zero, zero, show VM.units 0 = 0 from rfl, freeReceipt data] at next
    rw [zero, show VM.units 0 = 0 from rfl] at signed
    have eq : bodyCost work 0 = work := by simp [bodyCost, show Nat.toUInt32 0 = 0 from rfl]
    rw [eq] at signed
    exact code.zero layout image next (kept.keep (.refl _) fun _ lo _ => resetCount.same (by omega))
      (data.keep fun _ lo _ => resetCount.same (by omega)) machine dest signed above below
  rename_i nonempty
  rw [if_neg nonempty] at next
  refine ⟨_, t, ⟨(kept.charged data.above _).keep (.refl _)
    (fun _ lo _ => resetCount.same (by omega)), machine, dest, ?_, ?_, ?_,
    read_store _ _ _ _ (by decide)⟩, next⟩
  · cases route <;> exact count
  · cases route <;> exact parts
  · cases route <;> exact reader

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
