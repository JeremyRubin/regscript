import InputResume

/-! Complete verify_input after the deque call, including the resident
  workspace check, optional receipt copy and return to either wrapper. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper p : Nat} {valid : Bool}

structure FinishCode (code : List Insn) (start helper : Nat) : Prop where
  call : ResumeCode code start helper
  workspace : WorkspaceCode code helper
  exit : Epilogue code start

structure Published (m a : RAM) (base out : Nat) (ok : Bool) : Prop where
  keep : ∀ k, (k < base-48 ∨ base ≤ k) → (out = 0 ∨ ok = false ∨ k < out ∨ out+20 ≤ k) → a k = m k
  words : out ≠ 0 → ok = true → ∀ i ∈ [0,4,8,12,16],
    readLE a 4 (out + i) = readLE m 4 (base+80 + i)

theorem FinishCode.run (code : FinishCode (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+282) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (bounds : ∀ i, caller i < 2^64) (result : w 10 = valid.toNat)
    (workspace : readLE m 8 (base+32) = p) (resident : Resident domain base p m)
    (dest : readLE m 8 (base+16) = out) (safe : Output base out) :
    let ok := workspaceOK m p && valid
    ∃ t a, Preserved caller t ∧ t 10 = ok.toNat ∧ Published m a base out ok ∧
      Link.AtPC text domain s (fuel+53) pc t a := by
  let u := resumeRegs w p start valid
  have sp : u 2 = base := fixed.sp
  have called := code.call.call image hit stack fixed result workspace
  have held := fixed.resume p start valid
  have data : Resident domain (u 2) (u 10) m := by rw [sp]; exact resident
  obtain ⟨t, regs, bit, next⟩ := code.workspace.run image called data (held.fits bounds called)
    (pc := start+289) rfl
  let z := saved (u 2) u m
  have same (k : Nat) (lo : k < base-48 ∨ base ≤ k) : z k = m k :=
    saved.keep (by rw [sp]; exact lo) (sp ▸ resident.space)
  have kept : Stack domain base caller pc z := stack.keep fun k lo _ => same k (by omega)
  have ptr : readLE z 8 (base+16) = out :=
    (read_same _ _ fun k lo _ => same k (by omega)).trans dest
  have value : t 8 = valid.toNat := regs 8 rfl
  obtain ⟨r, abi, answer, done⟩ := code.exit.run image next kept (held.preserved regs)
    (finished := workspaceOK m p) bit value ptr safe
  refine ⟨r, _, abi, answer, ⟨?_, ?_⟩, done⟩
  · intro k lo outside
    unfold published
    split
    · exact same k lo
    rename_i copy
    obtain ⟨live, good⟩ := not_or.mp copy
    have away := (outside.resolve_left live).resolve_left good
    exact (copyResult.keep away).trans (same k lo)
  intro live success i mem
  rw [published, if_neg (by simp [live, success]), copyResult.words _ _ _ i mem]
  exact read_same _ _ fun k lo _ => same k (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
