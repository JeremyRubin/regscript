import InputSetupCode
import InputSetupMemory
import InputDecision

/-! Run through the clear call for every ABI-compliant host return, then
  initialize Machine from the authenticated program and stream descriptor. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start p stream len wire q : Nat} {ticks : UInt32}

theorem SetupCode.fill (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+157))) (ram : Covers s m domain)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (auth : w 10 ≠ 0) {post : Cpu → Prop}
    (resume : ∀ back t, Ready back t (ptr (start+163)) → Covers back (clearedRAM m base) domain →
      Restores w t → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  have branch := code.auth rv w
  rw [if_neg auth] at branch
  have next : Link.AtPC text domain s 1 (start+158) w m := by
    apply image.segment (by decide) ready ram
    rw [branch]
    exact Link.Reaches.tail _ _ _ _
  have args := next.then_tail image (by decide) (code.args rv w)
  have jump := args.then_tail image (by decide) (Replay.direct_call code.clear _)
  let target := put (clearArgs rv w) 1 (address (start+163))
  have := stack.top
  have := stack.room
  have dest : target 10 = base+80 := by
    change rv.plus (w 2) 80 = _
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have byte : target 11 = 0 := rfl
  have size : target 12 = 344 := rfl
  have valid : Link.FillCall domain target (start+163) := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [dest, size]; omega
    rw [dest, size]
    exact fun k lo hi => stack.mapped k (by omega) (by omega)
  apply Link.ThroughFills.call (w := target) jump valid
  intro back t ready ram same
  rw [dest, byte, size] at ram
  apply resume back t ready ram
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
  rw [same i ne quiet]
  simp only [target, clearArgs, put, free, ne, ↓reduceIte]

theorem Fixed.machine (fixed : Fixed base caller w) (same : Restores w t)
    (stream len p : Nat) : Fixed base caller (machineRegs rv t stream len p) := by
  unfold machineRegs
  iterate 8 refine Fixed.write ?_ _ _ (by decide)
  refine ⟨(same 2 (by decide) rfl).trans fixed.sp, ?_⟩
  intro i quiet ne free
  have link : i ≠ 1 := by simp [slots] at free; omega
  exact (same i link quiet).trans (fixed.held i quiet ne free)

theorem SetupCode.initialize (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s t (ptr (start+163)))
    (ram : Covers s (clearedRAM m base) domain) (same : Restores w t)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (arg : w 18 = wire)
    (workspace : readLE m 8 (base+32) = p)
    (descriptor : Mapped domain 16 (w 19)) (room : w 19+16 ≤ 2^64)
    (apart : w 19+16 ≤ base+80 ∨ base+424 ≤ w 19)
    (data : readLE m 8 (w 19) = stream) (length : readLE m 8 (w 19+8) = len) :
    Link.AtPC text domain s 16 (start+179) (machineRegs rv t stream len p)
      (machineRAM m base p (w 20) stream len wire (w 21)) := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 392) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have ptr (n : Nat) (small : n ≤ 8) : rv.plus (w 19) n = w 19+n :=
    Nat.mod_eq_of_lt (by omega)
  apply image.segment (by decide) ready ram
  rw [code.machine, same 2 (by decide) rfl, fixed.sp, same 19 (by decide) rfl,
    same 18 (by decide) rfl, arg, same 20 (by decide) rfl, same 21 (by decide) rfl,
    ptr 0 (by decide), ptr 8 (by decide), addr 32 (by decide), addr 64 (by decide),
    addr 72 (by decide), addr 104 (by decide), addr 112 (by decide), addr 134 (by decide),
    addr 144 (by decide), addr 152 (by decide), addr 392 (by decide)]
  refine Link.Reaches.load (fun k lo hi => descriptor k (by omega) (by omega))
    ((clearedRAM.keep (by omega)).trans data) ?_
  refine Link.Reaches.load (fun k lo hi => descriptor k (by omega) (by omega))
    ((clearedRAM.keep (by omega)).trans length) ?_
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
    ((clearedRAM.keep (by omega)).trans workspace) ?_
  iterate 8 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
