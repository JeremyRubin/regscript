import Zstd.Paged.RoutePrefix

/-! The match helper begins at the position after the literals. It
    handles page aliases, unowned source slots and partial progress
    before rejection. Successful stores compose with the plan. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}
variable {step : ZstdBounds.Sequence}
variable {r u : Registers} {pages : List Delivery}

theorem restoredFits (hit : Link.AtPC text domain s k pc t m)
    (kept : Restores w t) (bound : ∀ i, w i < 2^64) : ∀ i, t i < 2^64 := by
  apply fits hit
  intro i outside
  rw [kept i (by omega) (by simp [volatile]; omega)]
  exact bound i

theorem Before.finish (h : Before domain o w r m a initial work lo hi p old step data rest pages)
    (req : Input domain o w m initial work lo hi p old step)
    (slow : ¬Local old.size step.literals step.length step.distance)
    (hit : Link.AtPC text domain s k (ZstdPC.block+1203) r a) :
    ThroughPages domain o.visit o.arg (fun back ds =>
      Effect domain o w m initial work lo hi p old step back (pages ++ ds)) s := by
  obtain ⟨t,keep,link,ptr,distance,length,go⟩ := matchCall hit
  have kept : Restores w t := fun i ne quiet =>
    (keep i ne quiet).trans (h.kept i ne quiet)
  have stk := kept 2 (by decide) rfl
  have region := req.area.matchCall stk (ptr.trans ((h.kept 8 (by decide) rfl).trans req.ptr))
    (restoredFits go kept req.regs)
  rw [h.kept 23 (by decide) rfl,req.distance] at distance
  rw [h.kept 21 (by decide) rfl,req.length] at length
  apply (Match.callWire go region link h.hist (by rw [length,h.size]; exact req.size)
    (by rw [length]; exact req.bound)).map
  rintro back ds ⟨fuel,v,z,restore,outside,corr,exit⟩
  unfold Match.Outside Match.sp at outside
  rw [stk] at outside
  have away : MatchChanges (w 2) o a z := fun i nest _ pos owner buf last =>
    outside i (by omega) pos owner buf last
  refine ⟨v,z,fun i ne quiet _ => (restore i quiet).trans (kept i ne quiet),
    h.outside.after away,?_⟩
  have done := afterMatch exit
  unfold Match.Corresponds at corr
  rw [distance,length] at corr
  simp only [run,h.take,bind,Option.bind_some]
  cases eq : Zstd.wireCopy (some o.slot) (old ++ data.data) step.distance step.length with
  | none =>
    rw [eq] at corr
    have bad : v 10 = 0 := corr
    rw [if_pos bad] at done
    exact ⟨_,done⟩
  | some made =>
    rw [eq] at corr
    obtain ⟨ok,size,hist,trace,record⟩ := corr
    rw [if_neg (by omega)] at done
    refine ⟨.inr ⟨_,done⟩,by rw [size,h.size],away.pending req.area h.pending,hist,?_,
      h.record slow record⟩
    rw [← List.append_assoc,h.trace,trace]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
