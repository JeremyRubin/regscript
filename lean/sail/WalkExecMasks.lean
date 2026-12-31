import WalkExecReload

/-! Only the outermost routine return clears the adjacent preserve
  and dirty masks. A batch suspension branches to a fresh rs_batch_visit
  call with the restored execution reader. -/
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

variable {f : Suspended}

def resetMasks (v : Registers) (m : RAM) (n : Nat) :=
  if n ≠ 0 then m else storeLE m 4 (v 2+10056) 0

theorem resetMasks.keep {k : Nat} (other : k < v 2+10056 ∨ v 2+10060 ≤ k) :
    resetMasks v m n k = m k := by
  unfold resetMasks
  split
  · rfl
  exact store_outside _ _ _ _ _ other

theorem Driver.masks
    (d : Driver text domain s v w caller pc m owner (if n ≠ 0 then site+244 else site+243))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text) :
    Driver text domain s v w caller pc (resetMasks v m n) owner (site+244) := by
  unfold resetMasks
  split
  · rename_i nested
    rw [if_pos nested] at d
    exact d
  rename_i last
  rw [if_neg last] at d
  obtain ⟨fuel, hit⟩ := d.hit
  have := d.frame.top
  have := d.frame.room
  have step : Link.AtPC text domain s (fuel+1) (site+244) w (storeLE m 4 (v 2+10056) 0) := by
    apply hit.then_segment image (by decide)
    rw [code.clear, d.regs.pool, poolBase,
      show rv.plus (v 2+8184) 1872 = v 2+10056 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact d.update step (.refl _) (fun k lo hi => store_outside _ _ _ _ _ (by omega))

def AfterPop (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (batch : Bool) :=
  ∃ w, Driver text domain s v w caller pc m owner (if batch then site+246 else site+217)

theorem Driver.batch (d : Driver text domain s v w caller pc m owner (site+244))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (row : ReturnRow v m n f) (small : n < 255)
    (slot : w 11 = returnAddress v n) :
    AfterPop text domain s v caller pc m site owner f.batch := by
  obtain ⟨fuel, hit⟩ := d.hit
  have := entry.low
  have := entry.top
  have := entry.fits 2
  obtain ⟨lo, hi⟩ := returnAddress.bound (v := v) small
  have step : Link.AtPC text domain s (fuel+2) (if f.batch then site+246 else site+217)
      (put w 10 f.batch.toNat) m := by
    apply hit.then_segment image (by decide)
    rw [code.batch, slot,
      show rv.plus (returnAddress v n) 13 = returnAddress v n+13 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => entry.stack k (by omega) (by omega)) row.batch ?_
    dsimp only
    cases f.batch <;> exact Link.Reaches.tail _ _ _ _
  refine ⟨_, d.advance step ?_⟩
  intro k _ quiet
  have free : k ≠ 10 := by simp [volatile] at quiet; omega
  exact if_neg free

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
