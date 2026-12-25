import ExecPolicyLoadCompactCharge
import VerifierStreamCompact

/-! LOADCOMPACT uses the witness reader at machine+40. Failed
  decoding may still advance its cursor, but the meter changes only
  after a successful read with enough work remaining. -/
namespace RegScript.RV64.SailProof.PolicyOp.LoadCompact

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch WalkBatch.Preflight CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact fuel p total pos : Nat} {work : Work} {bs : List UInt8}

private theorem meter (active : Active domain v w pc m) (data : VerifyMachine domain v m work) :
    VerifyMachine domain v (Compact.after (v 10+40) (base v+544) p total bs m) work := by
  have := data.above
  have := active.stack.top
  refine ⟨data.above, data.room, data.mapped,
    fun zero => data.packed ((read_same _ _ ?_).symm.trans zero),
    (read_same _ _ ?_).trans data.spent, (read_same _ _ ?_).trans data.left⟩
  all_goals exact fun i lo hi => Compact.outside i (by omega) (by omega)

theorem Code.run (code : Code text policy compact)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+257) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (input : StreamView domain v m p total pos bs) (room : p+total < 2^64)
    (apart : ∀ i, p+pos ≤ i → i < p+total → i < v 10 ∨ v 10+360 ≤ i) :
    let a := Compact.after (v 10+40) (base v+544) p total bs m
    match VM.readCompact bs with
    | none => Answer text domain s v pc a false
    | some (n, rest) =>
      readLE a 8 (v 10+56) = total-rest.length ∧
      if work.remaining.toNat < fee n then Answer text domain s v pc a false
      else ∃ f t z, Active domain v t pc z ∧ t 12 = base v+16 ∧
        SourceOp.Borrow domain z (base v+16) (ReleaseWords.word n) ∧
        (∀ i, i < base v+16 ∨ base v+24 ≤ i → z i = receipt v a (bodyCost work (fee n)) i) ∧
        Link.AtPC text domain s f (policy+838) t z := by
  have := active.stack.top
  have := active.stack.fits 2
  have := data.above
  have := data.room
  have setup := hit.then_tail image (by decide) (code.args rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.target _)
  let t := put (put (put w 10 (rv.plus (w 8) 40)) 11 (rv.plus (w 2) 544)) 1 (address (policy+261))
  have reader : t 10 = v 10+40 := by
    change rv.plus (w 8) 40 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (by omega)
  have out : t 11 = base v+544 := by
    change rv.plus (w 2) 544 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, kept, status, back, result⟩ := stream_compact (pc := policy+261) code.leaf call
    rfl reader out (fun i lo hi => data.mapped i (by omega) (by omega)) input room data.room
    (by omega) apart
  have args : Active domain v t pc m :=
    ⟨((active.put 10 _ (by decide)).put 11 _ (by decide)).put 1 _ (by decide),
      active.machine, active.dest, active.kind, active.reader⟩
  have live : Active domain v u pc (Compact.after (v 10+40) (base v+544) p total bs m) :=
    args.keep kept (fun i lo hi => Compact.outside i (by omega) (by omega))
  have test := code.valid u
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at status
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    exact live.toFrame.answer layout image (back.then_tail image (by decide) test) zero
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [read] at status
    have one : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    obtain ⟨cursor, value⟩ := result n rest read
    exact ⟨cursor, code.charge layout image (back.then_tail image (by decide) test) live
      (meter active data) value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.LoadCompact
