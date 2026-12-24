import PolicyLiteral

/-! A zero curve width introduces a CompactSize descriptor ID.
  Only IDs 0 and 1 continue scanning. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def curveStatus (op : Alu) (k : Nat) := op.minus (op.plus 0 2) (op.ltU k 2)

def classified (op : Alu) (w : Registers) (k : Nat) :=
  let t := put (put w 10 k) 10 (op.ltU k 2)
  put (put t 12 (op.plus 0 2)) 12 (curveStatus op k)

structure CurveID (text : List Nat) (start compact : Nat) : Prop where
  read : ReadCompact text start compact 53
  args : ∀ op w, runSegment (loadLinked text 0) op 4 (start+51) w =
    runSegment (loadLinked text 0) op 2 (start+53)
      (put (put w 11 (op.plus (w 2) 8)) 10 (op.plus (w 8) 0))
  classify : ∀ op w, runSegment (loadLinked text 0) op 5 (start+56) w =
    .read 8 (op.plus (w 2) 8) fun n => .tail (address (start+21)) (classified op w n)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {compact k : Nat} {rest : List UInt8}

theorem curveStatus_eq (k : Nat) : curveStatus rv k = if k > 1 then 2 else 1 := by
  change sub 2 (sltu k 2) = _
  unfold sltu
  by_cases known : k < 2
  · rw [if_pos known, if_neg (by omega)]; rfl
  rw [if_neg known, if_pos (by omega)]; rfl

private theorem CurveID.finish (code : CurveID text start compact) (exit_ : Exit text start)
    (hit : Link.AtPC text domain s fuel (start+56) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a rest) (out : readLE a 8 (base v+8) = k)
    (read : VM.readCompact bs = some (k,rest)) :
    Done text domain s v pc p len m
      (if k > 1 then some .success else Wire.fixed (2+Wire.compactWidth k) (kind::0::bs)) := by
  have live (op : Alu) : Active v m (classified op w k) a := by
    unfold classified
    iterate 4 refine Active.write ?_ _ _ (by decide)
    exact h
  have step : Link.AtPC text domain s (fuel+5) (start+21) (classified rv w k) a := by
    apply hit.then_segment exit_.image (by decide)
    rw [code.classify, localSlot h r]
    exact Link.Reaches.load (fun i lo hi => r.stack i (by omega) (by omega)) out
      (Link.Reaches.tail _ _ _ _)
  apply exit_.finish step (live rv) r
  have value (op : Alu) : classified op w k 12 = curveStatus op k := rfl
  rw [value, curveStatus_eq]
  split
  · exact rfl
  obtain ⟨pre, width, eq⟩ := Wire.compact_prefix _ _ _ read
  rw [eq, ← width, Wire.CPolicyFrame.fixed_prefix, if_pos (by simp; omega),
    ← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, List.drop_left]
  exact ⟨rfl, input⟩

theorem CurveID.run (code : CurveID text start compact) (exit_ : Exit text start)
    (hit : Link.AtPC text domain s fuel (start+51) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed 6 kind (0::bs)) := by
  have setup := code.args rv w
  rw [Replay.direct_call code.read.call] at setup
  have call := hit.then_tail exit_.image (by decide) setup
  have args := ((h.write 11 (rv.plus (w 2) 8) (by decide)).write 10
    (rv.plus (w 8) 0) (by decide)).write 1 (address (start+55)) (by decide)
  have result := code.read.run exit_ call args r input rfl (h.arg r) (localSlot h r)
  simp only [Wire.CPolicyFrame.framed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases parsed : VM.readCompact bs with
  | none =>
    rw [parsed] at result
    exact result
  | some pair =>
    obtain ⟨k, rest⟩ := pair
    rw [parsed] at result
    obtain ⟨_, _, live, suffix, value, back⟩ := result
    exact code.finish (kind := kind) exit_ back live r suffix value parsed

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
