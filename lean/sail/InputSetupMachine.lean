import InputSetupCode
import InputSetupMemory
import InputDecision

/-! Run through memset for every return satisfying the fill contract, then
  initialize Machine from the authenticated program and stream descriptor. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start p stream len wire q : Nat} {ticks : UInt32}

theorem SetupCode.fill (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+140))) (ram : Covers s m domain)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (auth : w 10 ≠ 0) {post : Cpu → Prop}
    (resume : ∀ back t, Ready back t (ptr (start+146)) → Covers back (clearedRAM m base) domain →
      Restores w t → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  have branch := code.auth rv w
  rw [if_neg auth] at branch
  have next : Link.AtPC text domain s 1 (start+141) w m := by
    apply image.segment (by decide) ready ram
    rw [branch]
    exact Link.Reaches.tail _ _ _ _
  have args := next.then_tail image (by decide) (code.args rv w)
  have jump := args.then_tail image (by decide) (Replay.direct_call code.clear _)
  let target := put (clearArgs rv w) 1 (address (start+146))
  have := stack.top
  have := stack.room
  have dest : target 10 = base+96 := by
    change rv.plus (w 2) 96 = _
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have byte : target 11 = 0 := rfl
  have size : target 12 = 336 := rfl
  have valid : Link.FillCall domain target (start+146) := by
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
    (slot stream len bytes p env : Nat) : Fixed base caller (machineRegs rv t slot stream len bytes p env) := by
  unfold machineRegs
  iterate 9 refine Fixed.write ?_ _ _ (by decide)
  refine ⟨(same 2 (by decide) rfl).trans fixed.sp, ?_⟩
  intro i quiet ne free
  have link : i ≠ 1 := by simp [slots] at free; omega
  exact (same i link quiet).trans (fixed.held i quiet ne free)

theorem SetupCode.initialize {slot bytes env : Nat} (code : SetupCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s t (ptr (start+146)))
    (ram : Covers s (clearedRAM m base) domain) (same : Restores w t)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (arg : w 8 = wire)
    (item : readLE m 8 (base+32) = slot) (size : readLE m 8 (base+24) = bytes)
    (workspace : readLE m 8 (base+48) = p) (context : readLE m 8 (base+8) = env)
    (descriptor : Mapped domain 16 slot) (room : slot+16 ≤ 2^64)
    (apart : slot+16 ≤ base+96 ∨ base+432 ≤ slot)
    (data : readLE m 8 slot = stream) (length : readLE m 8 (slot+8) = len) :
    Link.AtPC text domain s 16 (start+162) (machineRegs rv t slot stream len bytes p env)
      (setupRAM m base p env stream len wire bytes) := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 400) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have ptr (n : Nat) (small : n ≤ 8) : rv.plus slot n = slot+n :=
    Nat.mod_eq_of_lt (by omega)
  apply image.segment (by decide) ready ram
  rw [code.machine, same 2 (by decide) rfl, fixed.sp, same 8 (by decide) rfl, arg,
    addr 32 (by decide), addr 152 (by decide), addr 24 (by decide), addr 160 (by decide),
    addr 48 (by decide), addr 80 (by decide), addr 8 (by decide), addr 88 (by decide),
    addr 120 (by decide), addr 128 (by decide), addr 400 (by decide)]
  have field (n : Nat) (small : n ≤ 48) : Mapped domain 8 (base+n) :=
    fun k lo hi => stack.mapped k (by omega) (by omega)
  refine Link.Reaches.load (field 32 (by decide)) ((clearedRAM.keep (by omega)).trans item) ?_
  rw [ptr 0 (by decide), ptr 8 (by decide)]
  refine Link.Reaches.load (fun k lo hi => descriptor k (by omega) (by omega))
    ((clearedRAM.keep (by omega)).trans data) ?_
  refine Link.Reaches.load (fun k lo hi => descriptor k (by omega) (by omega))
    ((clearedRAM.keep (by omega)).trans length) ?_
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (field 24 (by decide)) (x := bytes) ?_ ?_
  · rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega), clearedRAM.keep (by omega), size]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (field 48 (by decide)) (x := p) ?_ ?_
  · iterate 2 rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    rw [clearedRAM.keep (by omega), workspace]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (field 8 (by decide)) (x := env) ?_ ?_
  · iterate 3 rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    rw [clearedRAM.keep (by omega), context]
  iterate 4 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
