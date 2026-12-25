import WalkExecDirectVisit

/-! Classify the first ID of a call instruction. There is no
  terminator on this path. An absent or out-of-range ID and a
  forbidden RESTORE all return INVALID through both epilogues. -/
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

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}
variable {choice : Decision} {back : Cpu}

def DirectOutcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (count : Nat) (b : UInt8) :
    Decision → Prop
  | .invalid => ThroughFree text domain s v caller pc m site owner false
  | .complete => False
  | .routine id =>
    id.toNat < count ∧ ∃ w t r fuel,
      WalkCaller domain v w t caller pc m site owner ∧
      DirectCall v (callee start t) start b ∧
      Batch.Active domain (callee start t) (start+367) (poolBase v) r m ∧ r 10 = id.toNat ∧
      Link.AtPC text domain s fuel (l.start+14) r m

theorem WalkCaller.failed (c : WalkCaller domain v w t caller pc m site owner)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (out : Batch.CallResult text domain s (callee start t) (start+367) m false) :
    ThroughFree text domain s v caller pc m site owner false :=
  ((c.returned code out).failed driver.status driver.image (by decide) (by decide)).free
    driver.status driver.exit driver.image

theorem WalkCaller.readId (c : WalkCaller domain v w t caller pc m site owner)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (call : DirectCall v (callee start t) start b)
    (steps : Link.Runs text fuel s back)
    (out : Batch.FirstOutcome text domain back l (callee start t) (start+367) (poolBase v)
      count m choice) (initial : choice ≠ .complete) :
    DirectOutcome text domain s v caller pc m site start owner l count b choice := by
  cases choice with
  | complete => contradiction
  | invalid =>
    obtain ⟨_, held, zero, _, run, ready, ram⟩ := out
    exact c.failed code driver ⟨_, _, held, zero, _, steps.append run, ready, ram⟩
  | routine id =>
    obtain ⟨small, r, number, active, _, _, run, ready, ram⟩ := out
    exact ⟨small, w, t, r, _, c, call, active, number, _, steps.append run, ready, ram⟩

theorem initialId (xs : List UInt8) (count : Nat) : Batch.onWire false count xs ≠ .complete := by
  cases xs with
  | nil => simp [Batch.onWire]
  | cons id rest =>
    simp only [Batch.onWire, decideId, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
