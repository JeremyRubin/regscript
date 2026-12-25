import ExecPolicyArgCode
import VerifierStreamCompact
import PolicyConstCharge

/-! ARG and CONST share the decoded length test and the debit. For
  ARG the CompactSize call mutates the stream cursor, not the meter. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arg

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch WalkBatch.Preflight CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take fuel p total pos n : Nat} {work : Work} {bs : List UInt8}

private theorem meter (active : Active domain v w pc m) (data : VerifyMachine domain v m work) :
    VerifyMachine domain (stream v) (Compact.after (v 10+40) (base v+560) p total bs m) work := by
  have := data.above
  have := active.stack.top
  have machine : stream v 10 = v 10 := rfl
  refine ⟨data.above, data.room, data.mapped,
    fun zero => data.packed ((read_same _ _ ?_).symm.trans zero),
    (read_same _ _ ?_).trans data.spent, (read_same _ _ ?_).trans data.left⟩
  all_goals exact fun i lo hi => Compact.outside i (by omega) (by omega)

private theorem Code.fund (code : Code text policy compact take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+155) w m)
    (live : Active domain (stream v) w pc m)
    (data : VerifyMachine domain (stream v) m work)
    (zero : w 10 = 0) (value : readLE m 8 (base v+560) = n) :
    if 520 < n ∨ work.remaining.toNat < VM.units n then Answer text domain s v pc m false
    else ∃ f t, Active domain (stream v) t pc (receipt v m (bodyCost work (VM.units n))) ∧
      t 11 = n ∧ Link.AtPC text domain s f (policy+167) t (receipt v m (bodyCost work (VM.units n))) := by
  have bound := code.common.bound layout image hit live zero value
  by_cases big : 520 < n
  · rw [if_pos big] at bound
    rw [if_pos (.inl big)]
    exact answer bound
  rw [if_neg big] at bound
  obtain ⟨t, held, size, next⟩ := bound
  have pay := code.common.charge layout image next held size (Nat.le_of_not_lt big) data
  by_cases short : work.remaining.toNat < VM.units n
  · rw [if_pos short] at pay
    rw [if_pos (.inr short)]
    exact answer pay
  rw [if_neg short] at pay
  rw [if_neg (by omega)]
  exact ⟨_, pay⟩

theorem Code.read (code : Code text policy compact take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+146) w m)
    (active : Active domain v w pc m) (kind : v 12 = 1)
    (data : VerifyMachine domain v m work)
    (input : StreamView domain v m p total pos bs) (room : p+total < 2^64)
    (apart : ∀ i, p+pos ≤ i → i < p+total → i < v 10 ∨ v 10+360 ≤ i) :
    let a := Compact.after (v 10+40) (base v+560) p total bs m
    match VM.readCompact bs with
    | none => Answer text domain s v pc a false
    | some (n, rest) =>
      readLE a 8 (v 10+56) = total-rest.length ∧
      if 520 < n ∨ work.remaining.toNat < VM.units n then Answer text domain s v pc a false
      else ∃ f t, Active domain (stream v) t pc (receipt v a (bodyCost work (VM.units n))) ∧
        t 11 = n ∧ Link.AtPC text domain s f (policy+167) t (receipt v a (bodyCost work (VM.units n))) := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.above
  have := data.room
  have test := code.common.input w
  rw [if_neg (by have := active.kind; omega)] at test
  have start := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.select rv w)
  let r := put w 19 (rv.plus (w 8) 40)
  have selected : Active domain (stream v) r pc m := redirect active data.room
  have setup := start.then_tail image (by decide) (code.common.length rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.common.read _)
  let t := put (put (put r 11 (rv.plus (r 2) 560)) 10 (rv.plus (r 19) 0)) 1 (address (policy+152))
  have reader : t 10 = v 10+40 := by
    change rv.plus (r 19) 0 = _
    rw [show r 19 = v 10+40 from selected.reader]
    exact Nat.mod_eq_of_lt (by omega)
  have dst : t 11 = base v+560 := by
    change rv.plus (r 2) 560 = _
    rw [show r 2 = base v from active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, kept, status, back, result⟩ := stream_compact (pc := policy+152) code.length call
    rfl reader dst (fun i lo hi => data.mapped i (by omega) (by omega)) input room data.room
    (by omega) apart
  let a := Compact.after (v 10+40) (base v+560) p total bs m
  have args : Active domain (stream v) t pc m :=
    ⟨((selected.put 11 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide),
      selected.machine, selected.dest, selected.kind, selected.reader⟩
  have boundary : base (stream v) = base v := rfl
  have top : stream v 2 = v 2 := rfl
  have returned : Active domain (stream v) u pc a :=
    args.keep kept (fun i lo hi => Compact.outside i (by omega) (by omega))
  have live : Active domain (stream v) (put (put u 11 (rv.plus (u 10) 0)) 10 0) pc a :=
    ⟨(returned.put 11 _ (by decide)).put 10 _ (by decide),
      returned.machine, returned.dest, returned.kind, returned.reader⟩
  have valid := code.common.valid rv u
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at status
    rw [if_pos (show rv.plus (u 10) 0 = 0 by rw [show u 10 = 0 from status]; rfl)] at valid
    exact (restore live.toFrame active.stack).answer layout image (back.then_tail image (by decide) valid) rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [read] at status
    rw [if_neg (show rv.plus (u 10) 0 ≠ 0 by rw [show u 10 = 1 from status]; decide)] at valid
    obtain ⟨cursor, value⟩ := result n rest read
    exact ⟨cursor, code.fund layout image (back.then_tail image (by decide) valid) live
      (meter active data) rfl value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arg
