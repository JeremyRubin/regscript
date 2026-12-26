import ExecPolicyCurveNamedStore

/-! A scanned named id consumes one byte after the zero width. Its
  CompactSize read updates only the reader cursor and the local id slot. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve.Named

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy compact fuel p len : Nat} {work : Work}
  {id : UInt8} {rest : List UInt8}

private theorem Code.test (code : Code text policy compact)
    (layout : Layout (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel (policy+705) w m) (live : Live domain v w pc m)
    (room : v 10+352 ≤ 2^64) (above : v 2 ≤ v 10) (ok : w 10 = 1)
    (value : readLE m 8 (base v+16) = id.toNat) (valid : id = 0 ∨ id = 1) :
    Answer text domain s v pc (installed v m id) true := by
  have image := code.leaf.toImage
  have := live.stack.top
  have := live.stack.fits 2
  let t := checked rv w id.toNat
  have held : Live domain v t pc m := by
    apply live.keep _ fun _ _ _ => rfl
    unfold t checked
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have status : t 10 = 1 := by
    change rv.mask (w 10) (rv.ltU id.toNat 2) = _
    rw [ok]
    rcases valid with rfl | rfl <;> rfl
  have step : Link.AtPC text domain s (fuel+4) (policy+709) t m := by
    apply hit.then_segment image (by decide)
    rw [code.check, live.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) value ?_
    change Link.Reaches domain (if t 10 = 0 then _ else _) _ _
    rw [if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  have select := code.select t
  have isZero : t 11 = 0 ↔ id = 0 := by
    rw [← UInt8.toNat_inj]
    rfl
  by_cases zero : id = 0
  · rw [if_pos (isZero.mpr zero)] at select
    have next := (step.then_tail image (by decide) select).then_tail image (by decide) (code.zero t)
    exact code.install layout next (held.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl))
      room above status rfl (by rw [if_pos zero]; rfl)
  rw [if_neg (mt isZero.mp zero)] at select
  have next := (step.then_tail image (by decide) select).then_tail image (by decide) (code.one t)
  exact code.install layout next (held.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl))
    room above status rfl (by rw [if_neg zero]; rfl)

theorem Code.run (code : Code text policy compact) (layout : Layout (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel (policy+701) w m) (live : Live domain v w pc m)
    (machine : VerifyMachine domain v m work) (header : Mapped domain 24 (v 11))
    (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (id::rest)) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (valid : id = 0 ∨ id = 1) :
    ∃ a, Answer text domain s v pc a true ∧
      readLE a 8 (v 11+16) = len-rest.length ∧
      readLE a 4 (v 10+320) = id.toNat ∧ readLE a 4 (v 10+324) = (if id = 0 then 32 else 66) ∧
      readLE a 8 (v 10+328) = 0 ∧ readLE a 8 (v 10+336) = 0 ∧
      ∀ i, (i < base v+16 ∨ base v+24 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) →
        (i < v 10+320 ∨ v 10+344 ≤ i) → a i = m i := by
  have image := code.leaf.toImage
  have := live.stack.fits 2
  have := live.stack.top
  have entered := hit.then_tail image (by decide) (code.args rv w)
  have call := entered.then_tail image (by decide) (Replay.direct_call code.target _)
  let t := put (setup rv w) 1 (address (policy+705))
  have args : Live domain v t pc m :=
    ⟨((live.toFrame.put 11 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide),
      live.machine, live.reader⟩
  have reader : t 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [live.reader]
    exact Nat.mod_eq_of_lt (live.stack.fits 11)
  have out : t 11 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have read : VM.readCompact (id::rest) = some (id.toNat,rest) := by
    rcases valid with rfl | rfl <;> rfl
  obtain ⟨u, saved, status, back, result⟩ := operand_compact (pc := policy+705) code.leaf
    call rfl reader out header wire input (by omega) (by omega) (by omega)
  obtain ⟨tailReader,value⟩ := result _ _ read
  rw [read] at status
  let z := Compact.after (v 11) (base v+16) p len (id::rest) m
  have held : Live domain v u pc z :=
    args.keep saved (fun i lo hi => Compact.outside i (by omega) (by omega))
  have finished := code.test layout back held machine.room machine.above status value valid
  obtain ⟨a,b,c,d⟩ := installed.fields v z id
  refine ⟨installed v z id, finished, ?_, a,b,c,d,?_⟩
  · exact (read_same _ _ (fun i lo hi => installed.keep i (by omega))).trans tailReader.pos
  intro i slot cursor fields
  exact (installed.keep i fields).trans (Compact.outside i cursor slot)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve.Named
