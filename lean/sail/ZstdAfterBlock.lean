import ZstdInvoke

/-! The continuation starts at the real return address from
  compressed_block. A failed block skips the position read. A successful
  one must have filled exactly the requested output length. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM}
  {w v u t : Registers} {pc fuel : Nat}

private theorem sameWidth (pos size : Nat) (small : size ≤ 131072) :
    rv.ltU (rv.xor (rv.signed 32 pos) (rv.signed 32 size)) 1 = (decide (pos = size)).toNat := by
  have zero : sx 32 pos ^^^ sx 32 size = 0 ↔ pos = size := by
    constructor
    · intro h
      have eq := congrArg (fun x => x ^^^ sx 32 size) h
      have same : sx 32 pos = sx 32 size := by simpa [Nat.xor_assoc] using eq
      unfold sx at same
      split at same <;> split at same <;> omega
    rintro rfl
    exact Nat.xor_self _
  simp only [rv, sltu, Nat.lt_one_iff, zero]
  by_cases eq : pos = size <;> simp [eq]

def blockResult (v t : Registers) (z : RAM) :=
  if t 10 = 0 then 0 else (decide (readLE z 4 (stack v+16) = v 14)).toNat

private theorem checkPosition (h : DirectEntry domain v)
    (regs : LocalRegs v w t) (frame : ReturnFrame v w m z)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.decode+120) t z) :
    ∃ r, LocalRegs v w r ∧ r 10 = (decide (readLE z 4 (stack v+16) = v 14)).toNat ∧
      Link.AtPC Verifier.text domain s (fuel+5) (ZstdPC.decode+127) r z := by
  have := h.top
  have := h.fits 2
  let pos := readLE z 4 (stack v+16)
  let x := rv.xor (rv.signed 32 pos) (rv.signed 32 (v 14))
  let r := put (put (put (put t 10 (rv.signed 32 pos)) 11 (rv.signed 32 (v 14))) 10 x)
    10 (decide (pos = v 14)).toNat
  have same : Preserved t r := by
    intro i quiet
    have other : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [r, put, other, ↓reduceIte]
  refine ⟨r, regs.keep same, rfl, ?_⟩
  apply hit.then_segment verifier_image (k := 5) (by decide)
  rw [← Verifier.code, zstd_resident.check, regs.out,
    show rv.plus (stack v+8) 8 = stack v+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega))
    (show readLE z 4 (stack v+16) = pos from rfl) ?_
  rw [show rv.plus (stack v+8) 12 = stack v+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) (frame.size h) ?_
  dsimp only
  rw [sameWidth pos _ h.small]
  exact Link.Reaches.tail _ _ _ _

/-- Conditional on the block having returned with an intact caller
  frame. Its body and memory effects are separate execution obligations. -/
theorem zstdAfterBlock (h : DirectEntry domain v) (link : v 1 = address pc)
    (args : Arguments v w ZstdPC.raw) (frame : ReturnFrame v w m (frameRAM v a))
    (call : BlockCall v w u a ZstdPC.decode) (same : Preserved u t)
    (keep : ∀ i, live v i → z i = frameRAM v a i)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.decode+119) t z) :
    ∃ r, Preserved v r ∧ r 10 = blockResult v t z ∧
      Link.AtPC Verifier.text domain s (fuel+29) pc r z := by
  have regs := call.toLocalRegs.keep same
  have saved := frame.keep keep
  have step := zstd_resident.status rv t
  by_cases failed : t 10 = 0
  · rw [if_pos failed] at step
    have reject := hit.then_tail verifier_image (by decide) step
    obtain ⟨r, intact, result, back⟩ :=
      zstd_decode.unwind zstd_entry verifier_image h link args regs saved reject
    rw [blockResult, if_pos failed]
    refine ⟨r, intact, result.trans failed, ?_⟩
    have full := back.weaken 5
    rw [show 5+(fuel+1+23) = fuel+29 by omega] at full
    exact full
  rw [if_neg failed] at step
  have test := hit.then_tail verifier_image (by decide) step
  obtain ⟨r, localRegs, result, pop⟩ := checkPosition h regs saved test
  obtain ⟨r', intact, value, back⟩ :=
    zstd_decode.unwind zstd_entry verifier_image h link args localRegs saved pop
  rw [blockResult, if_neg failed]
  exact ⟨r', intact, value.trans result, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
