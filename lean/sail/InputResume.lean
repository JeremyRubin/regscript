import InputWorkspaceRun
import InputEpilogue
import RegScript.RV.Transfer

/-! After the deque return, save the verdict and call the linked
  workspace helper. Its call target and return address come from the image. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper p : Nat} {valid : Bool}

structure ResumeCode (code : List Insn) (start helper : Nat) : Prop where
  valid : ∀ op w, runSegment code op 2 (start+282) w =
    .tail (address (start+286)) (put w 8 (op.plus (w 10) 0))
  workspace : ∀ op w, runSegment code op 1 (start+286) w =
    .read 8 (op.plus (w 2) 32) fun p => .tail (address (start+287)) (put w 10 p)
  finish : Replay.callTarget code (start+287) = some (address helper)

def resumeRegs (w : Registers) (p start : Nat) (valid : Bool) :=
  put (put (put w 8 valid.toNat) 10 p) 1 (address (start+289))

theorem Fixed.resume (fixed : Fixed base caller w) (p start : Nat) (valid : Bool) :
    Fixed base caller (resumeRegs w p start valid) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 10 := by simp [slots] at free; simp [volatile] at quiet; omega
  simp only [resumeRegs, put, temp, ↓reduceIte]
  exact fixed.held i quiet ne free

theorem Fixed.fits (fixed : Fixed base caller w) (bounds : ∀ i, caller i < 2^64)
    (hit : Link.AtPC text domain s fuel start w m) : ∀ i, w i < 2^64 := by
  obtain ⟨_, _, entry, _⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := entry.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  rw [fixed.held i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact bounds i

theorem Fixed.preserved (fixed : Fixed base caller w) (kept : Preserved w u) :
    Fixed base caller u :=
  ⟨(kept 2 rfl).trans fixed.sp,
    fun i quiet ne free => (kept i quiet).trans (fixed.held i quiet ne free)⟩

theorem ResumeCode.call (code : ResumeCode (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+282) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (result : w 10 = valid.toNat) (workspace : readLE m 8 (base+32) = p) :
    Link.AtPC text domain s (fuel+5) helper (resumeRegs w p start valid) m := by
  have copy : rv.plus (w 10) 0 = valid.toNat := by rw [result]; cases valid <;> rfl
  have step := code.valid rv w
  rw [copy] at step
  have first := hit.then_tail image (by decide) step
  have loaded : Link.AtPC text domain s (fuel+3) (start+287)
      (put (put w 8 valid.toNat) 10 p) m := by
    have := stack.top
    have := stack.room
    apply first.then_segment image (k := 1) (by decide)
    rw [code.workspace, show put w 8 valid.toNat 2 = base from fixed.sp,
      show rv.plus base 32 = base+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) workspace
      (Link.Reaches.tail _ _ _ _)
  exact loaded.then_tail image (by decide) (Replay.direct_call code.finish _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
