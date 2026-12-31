import ZstdInvoke

/-! A malformed prefix or a decoded size different from the requested
  output length returns false through both linked decoder frames. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {v : Registers}
  {pc : Nat} {body : List Byte}

theorem zstdMismatch (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v) (source : Source domain v m body)
    (bad : prefixResult (v 11) body ≠ v 14) :
    Link.ThroughFills Verifier.text domain (fun back =>
      ∃ w u, Arguments v w ZstdPC.raw ∧ Preserved v u ∧ u 10 = 0 ∧
        Link.AtPC Verifier.text domain back 143 pc u (parsed v w m body)) s := by
  apply zstd_entry.invoke verifier_image entry ram h.toEntry h.small
  intro back w args hit
  obtain ⟨frame, t, regs, _, checked⟩ := zstd_decode.testPrefix zstd_prefix h source args hit
  rw [if_pos bad] at checked
  have reject := checked.then_tail verifier_image (by decide) (zstd_decode.reject _ _)
  obtain ⟨u, same, result, returned⟩ := zstd_decode.unwind zstd_entry verifier_image h link args
    (regs.keep (Preserved.put_reg _ 10 _ rfl)) frame reject
  exact .done ⟨w, u, args, same, result, returned⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
