import WalkBankLookup

/-! Compose the two ULEB32 reads with the cursor lookup. Each short
  read returns through the bank epilogue before the next call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

theorem Reader.call (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+54) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id)
    (sel : readLE a 4 (layout.bottom v+0) = selector)
    (distance : readLE a 4 (layout.bottom v+8) = arg) :
    Step text domain s v pc p len m wire
      (if selector ≠ 0 ∧ banks[(selector-1)/2]? = some id.toUInt8 then some bs else none) := by
  obtain ⟨_, _, _⟩ := scratch h
  have := h.room
  have := fields.pool.fits
  let t := put (binding rv w d selector arg) 1 (address (site+61))
  have first : Link.AtPC text domain s (fuel+7) cursor t a := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.relative.setup, machine, n.sp,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (layout.bottom v) 0 = layout.bottom v+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (layout.bottom v) 8 = layout.bottom v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load fields.pool.mapped (fields.pool.read n.same) ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) sel ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) distance ?_
    rw [Replay.direct_call r.relative.call]
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m t a := by
    unfold t binding
    iterate 6 refine Nested.write ?_ _ _ (by decide)
    exact n
  have out : t 13 = layout.bottom v+4 := by
    change rv.plus (w 2) 4 = _
    rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)
  exact r.lookup h first live link fields input rfl rfl out rfl rfl want

theorem Reader.relativeScan (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+44) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id) :
    Step text domain s v pc p len m wire (Bank.relative banks id bs) := by
  have code := r.relative.selector
  have first := r.test (wire := wire) h link code
    (r.wordRead h hit n input rd (by decide) code.setup code.target)
  unfold Bank.relative
  cases one : ReleaseBatch.u32 bs with
  | none =>
    rw [one] at first
    exact first
  | some x =>
    obtain ⟨sel, rest⟩ := x
    rw [one] at first
    obtain ⟨t, z, _, saved, live, same, next, data, selector⟩ := first
    have old : readLE z 1 (layout.bottom v+15) = id :=
      (read_same _ _ fun i l g => same i (by omega) (by omega) (by omega)).trans want
    have wordSite := r.relative.distance
    have second := r.test (wire := wire) h link wordSite
      (r.wordRead h next live data ((saved 8 (by decide) rfl).trans rd)
        (by decide) wordSite.setup wordSite.target)
    simp only [Option.bind_eq_bind, Option.bind]
    cases two : ReleaseBatch.u32 rest with
    | none =>
      rw [two] at second
      exact second
    | some y =>
      obtain ⟨arg, tail⟩ := y
      rw [two] at second
      obtain ⟨j, c, _, kept, now, untouched, step, more, distance⟩ := second
      have idVal : readLE c 1 (layout.bottom v+15) = id :=
        (read_same _ _ fun i l g => untouched i (by omega) (by omega) (by omega)).trans old
      have src : readLE c 4 (layout.bottom v+0) = sel :=
        (read_same _ _ fun i l g => untouched i (by omega) (by omega) (by omega)).trans selector
      have mReg := (kept 9 (by decide) rfl).trans ((saved 9 (by decide) rfl).trans machine)
      exact r.call h step now link fields more mReg idVal src distance

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
