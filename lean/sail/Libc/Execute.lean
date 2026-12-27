import Libc.Run
import Libc.Compare
import Libc.Fill
import Libc.Move

/-! Discharge memory calls with the linked implementations. The caller
continues from the actual post-return CPU state, including the library's
changes to caller-saved registers. No host response is supplied. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

variable {domain : Nat → Prop} {post : Cpu → Prop} {s u : Cpu}
  {fuel pc : Nat} {w : Registers} {m : RAM}

private theorem bound (entry : Ready s w (ptr pc)) (i : Fin 31) :
    w (i.val + 1) < 2^64 := by
  obtain ⟨x, eq, _⟩ := entry.gprs i
  rw [← eq]
  exact x.isLt

/-- The prefix can be empty only when the caller has no memory calls. -/
private def Prefix (s : Cpu) (post : Cpu → Prop) :=
  ∃ t, (s = t ∨ ∃ n, Link.Runs linked n s t) ∧ post t

private theorem resume {dest : Nat} {t : Registers} {a : RAM}
    (before : Link.Runs Verifier.text fuel s u)
    (entry : Ready u w (ptr pc)) (ram : Covers u m domain)
    (impl : Path domain pc w m dest t a)
    (next : ∀ back, Ready back t (ptr dest) → Covers back a domain → Prefix back post) :
    Prefix s post := by
  obtain ⟨_,back,steps,ready,covered⟩ := impl.execute entry ram
  have through := (lift before).append steps
  obtain ⟨last, rfl | ⟨n,rest⟩, done⟩ := next back ready covered
  · exact ⟨_, .inr ⟨_,through⟩, done⟩
  exact ⟨last, .inr ⟨_,through.append rest⟩, done⟩

theorem memory (calls : Link.ThroughMemory Verifier.text domain post s) :
    ∃ t, (s = t ∨ ∃ n, Link.Runs linked n s t) ∧ post t := by
  change Prefix s post
  induction calls with
  | done ok => exact ⟨_,.inl rfl,ok⟩
  | copy first call _ ih =>
    obtain ⟨_,before,entry,ram⟩ := first
    obtain ⟨t,impl,kept,_⟩ := copy call (bound entry 0) (bound entry 11)
    exact resume before entry ram impl (fun back ready data => ih back t ready data kept)
  | fill first call _ ih =>
    obtain ⟨_,before,entry,ram⟩ := first
    obtain ⟨t,impl,kept,_⟩ := fill call (bound entry 0) (bound entry 11) (bound entry 9)
    exact resume before entry ram impl (fun back ready data => ih back t ready data kept)
  | move first call _ ih =>
    obtain ⟨_,before,entry,ram⟩ := first
    obtain ⟨t,impl,kept,_⟩ := move call (bound entry 0) (bound entry 11)
    exact resume before entry ram impl (fun back ready data => ih back t ready data kept)
  | compare first call _ ih =>
    obtain ⟨_,before,entry,ram⟩ := first
    obtain ⟨t,impl,kept,answer⟩ := compare call (bound entry 0)
    exact resume before entry ram impl (fun back ready data => ih back t ready data kept answer)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
