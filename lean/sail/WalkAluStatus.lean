import WalkAlu

/-! The first unassigned slot returns SUCCESS. All earlier slots resume at the next instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

def scanned : List UInt8 → Option Wire.Frame
  | x::y::rest => if Extensions.Alu.slot x y ≥ 996 then some .success else some (.op [x,y] rest)
  | _ => none

theorem Reader.finish (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+78) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+244)) :
    Status text domain s v pc a (stepStatus (w 10)) := by
  obtain ⟨_, t, _, frame, eq, next⟩ := n.finish h r.leaf.toImage r.code.pop hit link
  have status := r.exit_.packed (next.then_tail r.leaf.toImage (by decide) (r.code.back t)) frame
  rw [eq] at status
  exact status

theorem Reader.classify (r : Reader text start site byte) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+20) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+244))
    (input : OperandReader (v 12) p len a bs) (mode : w 18 ≠ 0)
    (left : readLE a 1 (layout.bottom v+39) = x.toNat)
    (right : readLE a 1 (layout.bottom v+38) = y.toNat) :
    OperandStep text domain s v pc p len m (scanned (x::y::bs)) := by
  have := h.room
  have := h.top
  have := h.fits 2
  have := layout.top h
  have := layout.below h
  have : layout.size = 80 := rfl
  have next : Link.AtPC text domain s (fuel+10) (site+78) (classified rv w x.toNat y.toNat) a := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.classify w mode, n.sp,
      show rv.plus (layout.bottom v) 39 = layout.bottom v+39 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (layout.bottom v) 38 = layout.bottom v+38 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) left ?_
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) right
      (Link.Reaches.tail _ _ _ _)
  have frame : Nested layout domain v pc u m (classified rv w x.toNat y.toNat) a := by
    unfold classified
    iterate 9 refine Nested.write ?_ _ _ (by decide)
    exact n
  have status := r.finish h next frame link
  rw [classified_status] at status
  refine ⟨a, n.same, ?_⟩
  rw [scanned]
  by_cases test : Extensions.Alu.slot x y ≥ 996
  · rw [if_pos test] at status ⊢
    exact status
  rw [if_neg test] at status ⊢
  exact ⟨status, input⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
