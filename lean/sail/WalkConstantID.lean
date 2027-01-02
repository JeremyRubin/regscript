import WalkConstant
import WalkUnaryRoute

/-! The packed SPECSTR row routes IDs 16 through 22 to rs_initial_state.
  Its scan entry returns COMPLETE before allocating a frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 380000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel k : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs rest : List UInt8} {b tag : UInt8}

private theorem Reader.initial (r : Reader text start compact take)
    (hit : Link.AtPC text domain s fuel (start+371) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (scan : rv.plus (w 8) 0 ≠ 0) (input : OperandReader (v 12) p len a rest) :
    OperandStep text domain s v pc p len m (some (.op [tag] rest)) := by
  let u := put (initialArgs rv w) 1 (address (start+375))
  have args : Frame domain v pc u a := by
    unfold u initialArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have setup := r.code.initial rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have guard := r.code.modeTest u
  rw [if_neg (show u 13 ≠ 0 from scan)] at guard
  have short := call.then_tail r.leaf.toImage (by decide) guard
  have ret := r.code.scanned rv u
  rw [show u 1 = address (start+375) from rfl,
    target_aligned r.code.aligned (by unfold address origin; omega), dispatch_zero] at ret
  have next := short.then_tail r.leaf.toImage (by decide) ret
  have done := next.then_tail r.leaf.toImage (by decide) (r.code.back _)
  exact ⟨_, same, r.tail.exit_.packed done (args.write 10 _ (by decide)), input⟩

private theorem above (k : Nat) (bound : k < 2^64) :
    6 < (k + (2^64 - 16)) % 2^64 ↔ ¬ (16 ≤ k ∧ k ≤ 22) := by
  by_cases small : k < 16
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show k + (2^64 - 16) = k - 16 + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem selectDestination (w : Registers) (start k : Nat) (bound : k < 2^64) :
    (if rv.plus 0 6 < rv.plus k (2^64-16) then Trace.tail (address (start+434)) w
      else Trace.tail (address (start+371)) w) =
      Trace.tail (address (if 16 ≤ k ∧ k ≤ 22 then start+371 else start+434)) w := by
  have outside : rv.plus 0 6 < rv.plus k (2^64-16) ↔ ¬(16 ≤ k ∧ k ≤ 22) := above k bound
  by_cases selected : 16 ≤ k ∧ k ≤ 22
  · rw [if_neg (fun e => outside.mp e selected), if_pos selected]
  rw [if_pos (outside.mpr selected), if_neg selected]

def specFrame (tag : UInt8) (bs : List UInt8) : Option Wire.Frame :=
  if tag = 0x37 ∨ tag = 0x3f then some .success else some (.op [tag] bs)

private theorem Reader.finish (r : Reader text start compact take)
    (h : Caller domain v pc p len) (scan : v 11 ≠ 0)
    (t : Registers) (live : Frame domain v pc t a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a bs) (mode : t 8 = v 11) (val : t 12 = k)
    (marker : tag = 0x37 ∨ tag = 0x3f ↔ ¬(16 ≤ k ∧ k ≤ 22) ∧ k > 6)
    (next : Link.AtPC text domain s fuel
      (if 16 ≤ k ∧ k ≤ 22 then start+371 else start+434) t a) :
    OperandStep text domain s v pc p len m (specFrame tag bs) := by
  simp only [specFrame, marker]
  by_cases selected : 16 ≤ k ∧ k ≤ 22
  · rw [if_pos selected] at next
    rw [if_neg (fun a => a.1 selected)]
    have active : rv.plus (t 8) 0 ≠ 0 := by
      rw [show t 8 = v 11 from mode, show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (h.fits 11)]
      exact scan
    exact r.initial (tag := tag) next live same active input
  rw [if_neg selected] at next
  simp only [selected, not_false_eq_true, true_and]
  have classify := r.code.standard rv t
  dsimp only at classify
  rw [if_pos (show t 8 ≠ 0 by rw [show t 8 = v 11 from mode]; exact scan)] at classify
  have kept : Frame domain v pc (Constant.identify rv t (t 12)) a := by
    unfold Constant.identify
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact live
  have status := r.tail.exit_.packed (next.then_tail r.leaf.toImage (by decide) classify) kept
  change Status text domain s v pc _ (stepStatus (reserved rv (t 12))) at status
  rw [val,reserved_id] at status
  by_cases reserved : k > 6
  · rw [if_pos reserved] at status ⊢
    exact ⟨_, same, status⟩
  rw [if_neg reserved] at status ⊢
  exact ⟨_, same, status, input⟩
private theorem specFacts (tag : UInt8) (low : 47 < tag.toNat) (high : tag.toNat ≤ 63) :
    let k := specId rv (lo tag)
    k < 2^64 ∧ (tag = 0x37 ∨ tag = 0x3f ↔ ¬(16 ≤ k ∧ k ≤ 22) ∧ k > 6) := by
  intro k
  let i : Fin 16 := ⟨tag.toNat - 48, by omega⟩
  have eq : tag = (i.val + 48).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [i] <;> omega
  unfold k
  rw [eq]
  exact (show ∀ j : Fin 16, let x := (j.val + 48).toUInt8
    let d := specId rv (lo x)
    d < 2^64 ∧ (x = 0x37 ∨ x = 0x3f ↔ ¬(16 ≤ d ∧ d ≤ 22) ∧ d > 6)
    by decide +kernel) i

private theorem selector_fields (op : Alu) (frame : Frame domain v pc w a) (mode : w 8 = v 11) :
    let t := selector op w
    Frame domain v pc t a ∧ t 8 = v 11 ∧ t 12 = specId op (w 11) ∧
      t 15 = op.plus 0 6 ∧ t 11 = op.plus (specId op (w 11)) (2^64-16) := by
  refine ⟨?_,mode,rfl,rfl,rfl⟩
  unfold selector
  iterate 6 refine Frame.write ?_ _ _ (by decide)
  exact frame

theorem Reader.spec (r : Reader text start compact take)
    (h : Caller domain v pc p len) (scan : v 11 ≠ 0)
    (ready : Unary.Consumed text domain s v pc start b tag p len bs m)
    (low : 47 < tag.toNat) (high : tag.toNat ≤ 63) :
    OperandStep text domain s v pc p len m (specFrame tag bs) := by
  obtain ⟨n,w,frame,same,input,mode,_,_,field,_,_,_,hit⟩ := ready
  rw [Unary.offset, if_neg (by omega)] at hit
  obtain ⟨live, mode', val, six, test⟩ := selector_fields rv frame mode
  rw [field] at val test
  obtain ⟨bound, marker⟩ := specFacts tag low high
  have route := r.code.classify rv w
  dsimp only at route
  rw [six, test, selectDestination _ _ _ bound] at route
  have next := hit.then_tail r.leaf.toImage (by decide) route
  have done := r.finish (tag := tag) h scan _ live same input mode' val marker next
  exact done

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
