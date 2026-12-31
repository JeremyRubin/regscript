import WalkExecCallStack

/-! A live routine with unread bytes goes straight to rs_walk_step.
  An exhausted reader needs a second test of the shared frame depth. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {fs : List Suspended} {f : Suspended}

theorem AtLoop.active (loop : AtLoop text domain s v caller pc m site owner)
    (code : ExecEntry (loadLinked text 0) site start) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (stack : ReturnStack v m (f::fs)) :
    ∃ w, Driver text domain s v w caller pc m owner (site+219) ∧ w 10 = fs.length+1 := by
  obtain ⟨w, d⟩ := loop
  obtain ⟨fuel, hit⟩ := d.hit
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have bound := stack.small
  rw [List.length_cons] at bound
  have signed : rv.signed 32 (f::fs).length = fs.length+1 := by
    simp only [rv, sx, List.length_cons]
    split <;> omega
  have step : Link.AtPC text domain s (fuel+2) (site+219) (put w 10 (fs.length+1)) m := by
    apply hit.then_segment image (by decide)
    rw [code.count, d.regs.pool, poolBase,
      show rv.plus (v 2+8184) 1848 = v 2+10032 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => entry.stack k (by omega) (by omega)) stack.count ?_
    dsimp only
    rw [signed, if_neg (show put w 10 (fs.length+1) 10 ≠ 0 from Nat.succ_ne_zero _)]
    exact Link.Reaches.tail _ _ _ _
  have same : Restores w (put w 10 (fs.length+1)) := by
    intro k _ quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg free
  exact ⟨_, d.advance step same, rfl⟩

theorem Driver.range (d : Driver text domain s v w caller pc m owner (site+219))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) :
    ∃ t, Driver text domain s v t caller pc m owner
      (if readLE m 8 (v 2+10104) ≠ readLE m 8 (v 2+10096) then site+266 else site+222) ∧
      t 10 = w 10 := by
  obtain ⟨fuel, hit⟩ := d.hit
  have := entry.low
  have := entry.top
  have := entry.fits 2
  let len := readLE m 8 (v 2+10096)
  let pos := readLE m 8 (v 2+10104)
  let t := put (put w 11 len) 12 pos
  have step : Link.AtPC text domain s (fuel+3)
      (if pos ≠ len then site+266 else site+222) t m := by
    apply hit.then_segment image (by decide)
    rw [code.range, d.args.baseAddress,
      show rv.plus (v 2+9728) 368 = v 2+10096 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 376 = v 2+10104 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => entry.stack k (by omega) (by omega)) (rfl : _ = len) ?_
    refine Link.Reaches.load (fun k lo hi => entry.stack k (by omega) (by omega)) (rfl : _ = pos) ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have same : Restores w t := by
    intro k _ quiet
    have free : k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
    simp only [t, put, free, ↓reduceIte]
  exact ⟨_, d.advance step same, rfl⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
